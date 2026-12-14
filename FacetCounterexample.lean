import Std
/-!
# A shared-facet counterexample in Q₈

The vertex set is indexed by coordinates starting at 0. For a face the entry
`none` means free; `some v` means fixed at v. Orienting the cube relative to the
vertex 225, count fixed entries which differ from the corresponding bit of 225.
The fifteen deleted points meet every 4-face with count 2.
-/

namespace FacetCounterexample

abbrev Vertex (n : Nat) := Fin n → Bool

instance vertexDec (n : Nat) : DecidableEq (Vertex n) :=
  fun x y => decidable_of_iff (∀ i, x i = y i) ⟨funext, fun h i => congrFun h i⟩

variable {n k : Nat}

structure Face (n k : Nat) where
  pin : Fin n → Option Bool
  dimension : (List.finRange n).countP (fun i => (pin i).isSome) + k = n

def Face.Contains (f : Face n k) (v : Vertex n) : Prop :=
  ∀ i a, f.pin i = some a → v i = a

def Face.Intact (f : Face n k) (S : List (Vertex n)) : Prop :=
  ∀ v ∈ S, ¬f.Contains v

def Face.direction (f : Face n k) : Fin n → Bool := fun i => (f.pin i).isNone

def IsDirection (d : Fin n → Bool) (k : Nat) : Prop :=
  (List.finRange n).countP d = k

/-- Every restriction of the parent face also holds on the subface. -/
def Face.Refines {j : Nat} (g : Face n j) (f : Face n k) : Prop :=
  ∀ i a, f.pin i = some a → g.pin i = some a

/-- This is exactly containment of vertex sets, not a weaker incidence condition. -/
theorem refines_iff {j : Nat} (g : Face n j) (f : Face n k) :
    g.Refines f ↔ ∀ v, g.Contains v → f.Contains v := by
  constructor
  · intro h v hv i a ha
    exact hv i a (h i a ha)
  · intro h i a ha
    let v : Vertex n := fun x => (g.pin x).getD (!a)
    have hv : g.Contains v := by
      intro x b hb
      simp [v,hb]
    have eq := h v hv i a ha
    unfold v at eq
    cases e : g.pin i with
    | none => cases a <;> simp [e] at eq
    | some b =>
      simp [e] at eq
      exact congrArg some eq

/-- Distinct k-faces adjacent precisely when they share a (k-1)-face. -/
def Adjacent (f g : Face n k) : Prop :=
  f ≠ g ∧ ∃ t : Face n (k-1), t.Refines f ∧ t.Refines g

/-- All vertices of a path, including its two endpoints, must be intact faces. -/
inductive Reach (S : List (Vertex n)) (f : Face n k) : Face n k → Prop
  | start : f.Intact S → Reach S f f
  | step {g h : Face n k} : Reach S f g → Adjacent g h → h.Intact S → Reach S f h

theorem Reach.intact {S : List (Vertex n)} {f g : Face n k} (h : Reach S f g) :
    g.Intact S := by
  cases h with
  | start hf => exact hf
  | step _ _ hg => exact hg

/-- A single shared-facet component contains a face in every k-direction. -/
def HasUniversal (k : Nat) (S : List (Vertex n)) : Prop :=
  ∃ f : Face n k, f.Intact S ∧ ∀ d, IsDirection d k →
    ∃ g : Face n k, g.direction = d ∧ Reach S f g

def ConjectureAt (n k : Nat) : Prop :=
  ∀ S : List (Vertex n), S.Nodup → S.length < 2 ^ (n-k) → HasUniversal k S

/-- The same invariant works with any dimension, pole vertex and positive k. -/
def score (o : Vertex n) (t : Fin n → Option Bool) : Nat :=
  (List.finRange n).countP (fun i => t i == some (!o i))

theorem split_score (o : Vertex n) (f : Face n k) :
    score o f.pin + score (fun i => !o i) f.pin + k = n := by
  have aux (l : List (Fin n)) :
      l.countP (fun i => f.pin i == some (!o i)) +
      l.countP (fun i => f.pin i == some (!(!o i))) =
      l.countP (fun i => (f.pin i).isSome) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.countP_cons]
      cases h : f.pin x with
      | none => simpa using ih
      | some b =>
        cases b <;> cases h' : o x <;> simp only [beq_self_eq_true, Bool.not_false,
          Bool.not_true, Option.isSome_some] <;> simp at * <;> omega
  unfold score
  rw [aux]
  exact f.dimension

theorem score_mono (o : Vertex n) {j : Nat} {g : Face n j} {f : Face n k}
    (h : g.Refines f) : score o f.pin ≤ score o g.pin := by
  have aux (l : List (Fin n)) :
      l.countP (fun i => f.pin i == some (!o i)) ≤
      l.countP (fun i => g.pin i == some (!o i)) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      simp only [List.countP_cons]
      apply Nat.add_le_add ih
      by_cases e : f.pin x = some (!o x)
      · simp [e, h x _ e]
      · simp [e]
  exact aux _

theorem adjacent_score (o : Vertex n) {f g : Face n k} (h : Adjacent f g) :
    score o g.pin ≤ score o f.pin + 1 := by
  obtain ⟨_,t,hf,hg⟩ := h
  have h₁ := score_mono o hg
  have h₂ := score_mono (fun i => !o i) hf
  have h₃ := split_score o f
  have h₄ := split_score o t
  omega

theorem barrier (o : Vertex n) (S : List (Vertex n)) (q : Nat)
    (avoid : ∀ g : Face n k, g.Intact S → score o g.pin ≠ q)
    {f g : Face n k} (path : Reach S f g) :
    score o f.pin < q ↔ score o g.pin < q := by
  induction path with
  | start _ => exact Iff.rfl
  | @step g h path adj intact ih =>
    have l := adjacent_score o adj
    have rev : Adjacent h g := by
      obtain ⟨ne,t,hg,hh⟩ := adj
      exact ⟨Ne.symm ne,t,hh,hg⟩
    have r := adjacent_score o rev
    have ng := avoid g path.intact
    have nh := avoid h intact
    omega

def bits (x : Nat) : Vertex 8 := fun i => x.testBit i.val

def deleted : List (Vertex 8) :=
  [0, 144, 120, 36, 204, 66, 170, 246, 9, 85, 189, 51, 219, 135, 111].map bits

def pole : Vertex 8 := bits 225

theorem distinct : deleted.Nodup := by decide +kernel
theorem strict : deleted.length < 2 ^ (8-4 : Nat) := by decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def goodPair (i j k l : Fin 8) : Prop :=
  ∃ v ∈ deleted, v i = !pole i ∧ v j = !pole j ∧ v k = pole k ∧ v l = pole l

instance (i j k l : Fin 8) : Decidable (goodPair i j k l) := by
  unfold goodPair
  infer_instance

def ordered (i j k l : Fin 8) : Prop :=
  i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
instance (i j k l : Fin 8) : Decidable (ordered i j k l) := by
  unfold ordered
  infer_instance

theorem covers : ∀ i j k l : Fin 8, ordered i j k l → goodPair i j k l := by
  decide +kernel

private theorem list_two {α : Type} {l : List α} (h : l.length = 2) :
    ∃ i j, l = [i,j] := by
  cases l with
  | nil => simp at h
  | cons i l =>
    cases l with
    | nil => simp at h
    | cons j l =>
      simp at h
      exact ⟨i,j,by rw [h]⟩

theorem two_pins (o : Vertex n) (t : Fin n → Option Bool) (h : score o t = 2) :
    ∃ i j, i < j ∧ ∀ x, t x = some (!o x) ↔ x = i ∨ x = j := by
  let l := (List.finRange n).filter (fun i => t i == some (!o i))
  have hl : l.length = 2 := by
    unfold score at h
    rw [List.countP_eq_length_filter] at h
    exact h
  have nd : l.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have mem (x) : x ∈ l ↔ t x = some (!o x) := by simp [l]
  obtain ⟨i,j,hij⟩ := list_two hl
  have sub (x) : t x = some (!o x) ↔ x=i ∨ x=j := by
    rw [←mem,hij]
    simp
  have ne : i ≠ j := by simpa [hij] using nd
  by_cases e : i < j
  · exact ⟨i,j,e,sub⟩
  · exact ⟨j,i,by omega, fun x => (sub x).trans or_comm⟩

/-- An intact face cannot cross the middle level. -/
theorem avoids_middle (f : Face 8 4) (hf : f.Intact deleted) :
    score pole f.pin ≠ 2 := by
  intro h
  have balance := split_score pole f
  have low : score (fun i => !pole i) f.pin = 2 := by omega
  obtain ⟨i,j,hij,hi⟩ := two_pins pole f.pin h
  obtain ⟨k,l,hkl,hk⟩ := two_pins (fun i => !pole i) f.pin low
  simp only [Bool.not_not] at hk
  have sep (x y) (hx : x = i ∨ x = j) (hy : y = k ∨ y = l) : x ≠ y := by
    rintro rfl
    have e := Option.some.inj (((hi x).mpr hx).symm.trans ((hk x).mpr hy))
    cases t : pole x <;> simp [t] at e
  obtain ⟨v,hv,vi,vj,vk,vl⟩ := covers i j k l
    ⟨hij,hkl,sep i k (.inl rfl) (.inl rfl),sep i l (.inl rfl) (.inr rfl),
      sep j k (.inr rfl) (.inl rfl),sep j l (.inr rfl) (.inr rfl)⟩
  apply hf v hv
  intro x b hb
  by_cases e : b = pole x
  · have hx := (hk x).mp (hb.trans (congrArg some e))
    rw [e]
    rcases hx with rfl | rfl <;> assumption
  · have en : b = !pole x := by cases b <;> cases hp : pole x <;> simp_all
    have hx := (hi x).mp (hb.trans (congrArg some en))
    rw [en]
    rcases hx with rfl | rfl <;> assumption

def Hit (t : Fin 8 → Option Bool) : Prop :=
  ∃ v ∈ deleted, ∀ i, t i = none ∨ t i = some (v i)

instance (t : Fin 8 → Option Bool) : Decidable (Hit t) := by
  unfold Hit
  infer_instance

theorem not_hit (f : Face 8 4) (hf : f.Intact deleted) : ¬ Hit f.pin := by
  rintro ⟨v,hv,h⟩
  apply hf v hv
  intro i b hb
  rcases h i with hn | he
  · simp [hb] at hn
  · exact Option.some.inj (he.symm.trans hb)

def leftPins (a b c d : Bool) : Fin 8 → Option Bool :=
  fun i => if i=1 then some a else if i=2 then some b else if i=3 then some c
           else if i=4 then some d else none

def rightPins (a b c d : Bool) : Fin 8 → Option Bool :=
  fun i => if i=0 then some a else if i=5 then some b else if i=6 then some c
           else if i=7 then some d else none

theorem left_check : ∀ a b c d : Bool,
    score pole (leftPins a b c d) = 4 ∨ Hit (leftPins a b c d) := by decide +kernel
theorem right_check : ∀ a b c d : Bool,
    score pole (rightPins a b c d) = 0 ∨ Hit (rightPins a b c d) := by decide +kernel

theorem pin_of_direction {f : Face n k} {d : Fin n → Bool}
    (e : f.direction = d) (i : Fin n) :
    f.pin i = if d i then none else some ((f.pin i).getD false) := by
  have h := congrFun e i
  simp only [Face.direction] at h
  rw [←h]
  cases f.pin i <;> rfl

private theorem cases8 : ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨
    i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +kernel

theorem score225 (f : Face 8 4) (hf : f.Intact deleted) (h : f.direction = bits 225) :
    score pole f.pin = 4 := by
  let v : Vertex 8 := fun i => (f.pin i).getD false
  have e : f.pin = leftPins (v 1) (v 2) (v 3) (v 4) := by
    funext i
    rw [pin_of_direction h i]
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have a := left_check (v 1) (v 2) (v 3) (v 4)
  rw [←e] at a
  exact a.resolve_right (not_hit f hf)

theorem score30 (f : Face 8 4) (hf : f.Intact deleted) (h : f.direction = bits 30) :
    score pole f.pin = 0 := by
  let v : Vertex 8 := fun i => (f.pin i).getD false
  have e : f.pin = rightPins (v 0) (v 5) (v 6) (v 7) := by
    funext i
    rw [pin_of_direction h i]
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have a := right_check (v 0) (v 5) (v 6) (v 7)
  rw [←e] at a
  exact a.resolve_right (not_hit f hf)

theorem impossible : ¬ HasUniversal 4 deleted := by
  rintro ⟨f,_,h⟩
  have dir30 : IsDirection (bits 30) 4 := by unfold IsDirection; decide +kernel
  have dir225 : IsDirection (bits 225) 4 := by unfold IsDirection; decide +kernel
  obtain ⟨g,hg,pg⟩ := h _ dir30
  obtain ⟨t,ht,pt⟩ := h _ dir225
  have same := (barrier pole deleted 2 avoids_middle pg).symm.trans
    (barrier pole deleted 2 avoids_middle pt)
  rw [score30 g pg.intact hg, score225 t pt.intact ht] at same
  omega

theorem counterexample : ¬ ConjectureAt 8 4 := by
  intro c
  exact impossible (c deleted distinct strict)

theorem not_general :
    ¬ (∀ n k : Nat, 1 ≤ k → k < n → ConjectureAt n k) := by
  intro c
  exact counterexample (c 8 4 (by decide +kernel) (by decide +kernel))

#print axioms refines_iff
#print axioms barrier
#print axioms distinct
#print axioms strict
#print axioms covers
#print axioms avoids_middle
#print axioms score225
#print axioms score30
#print axioms impossible
#print axioms counterexample
#print axioms not_general
end FacetCounterexample

