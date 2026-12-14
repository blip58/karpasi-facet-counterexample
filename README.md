# A counterexample to the facet-connectivity conjecture for subcubes

This note concerns **Conjecture 2** in [karpasi, “Two possible generalizations of a theorem of Kotlov about the Hamming Cube,” MathOverflow 285963 (2017)](https://mathoverflow.net/questions/285963/two-possible-generalizations-of-a-theorem-of-kotlov-about-the-hamming-cube). It does not refute the ordinary vertex-connectivity assertion of Conjecture 1.

**Claim.** In the eight-dimensional Boolean cube, fifteen vertex deletions can leave no facet-connected component of intact four-dimensional coordinate faces that realizes every orientation. This is below the proposed threshold $2^{8-4}=16$.

## Construction

Write a vertex of $Q_8$ as $(u,v)$ with $u,v\in\{0,1\}^4$. Let $|u|$ denote its Hamming weight and $\bar u$ its bitwise complement. Put

$$
g(u)=
\begin{cases}
u,&|u|=2,\\
\bar u,& |u|\ne 2,
\end{cases}
\qquad
S=\{(u,g(u)):u\ne1111\}.
$$

There are exactly fifteen deleted vertices. The map $g$ is an involution on the four-cube, with $g(1111)=0000$.

## Proof

A four-face fixes four coordinates and leaves four free. Call it balanced if precisely two of its fixed values are ones. **Every balanced four-face meets $S$.** To see this, pair each left coordinate $u_i$ with its right partner $v_i$.

* If no pair has two different prescribed values, the prescriptions are consistent with $v=u$. At most two indices of $u$ are forced to 1 and at most two are forced to 0. Complete $u$ to weight two. This gives a deleted vertex.
* Otherwise one pair is prescribed opposite values. No pair can then be prescribed two equal values: the first pair already used one 1 and one 0, leaving one of each. Hence the prescriptions are consistent with $v=\bar u$. They involve at most three indices, so a free index lets us choose $u$ of odd weight. This too gives a deleted vertex.

For an intact four-face $F$, let $h(F)$ be the number of ones among its four fixed coordinates. We have just shown that $h(F)\ne2$. Two distinct four-faces sharing a three-facet retain three common fixed coordinates with the same values, so their $h$ values differ by at most one. No facet path can therefore connect $h\le1$ to $h\ge3$.

Now consider two orientations:

* If the right four coordinates are free, the only intact face fixes $u=1111$, with $h=4$.
* If the left four coordinates are free, the only intact face fixes $v=0000$, with $h=0$, since $g$ is a bijection.

No one component contains both orientations. This proves the claim. $\square$

## A design interpretation

In fact the fourteen points with either $|u|=2$ or $|u|$ odd already hit all balanced four-faces. Identifying a point with its support, these fourteen four-subsets form a Steiner quadruple system on eight points. A triple containing a full coordinate pair extends uniquely to a union of two full pairs. A triple meeting three distinct pairs extends uniquely to a transversal of odd left weight. Thus every triple lies in exactly one block. Each pair lies in three blocks, and two additional forbidden points can exclude at most two of those three. The fifteenth deletion, $(0000,1111)$, is what makes the two exceptional orientations force opposite sides of the barrier.

## Formal certificate

[FacetCounterexample.lean](FacetCounterexample.lean) proves the refutation with the Lean 4.35.0 standard distribution. The key declarations are `FacetCounterexample.counterexample : ¬ ConjectureAt 8 4` (inside the namespace) and `FacetCounterexample.not_general`. A face is represented by its fixed or free coordinates. The file defines adjacency by a shared facet and reachability by paths of intact faces. It proves that the count can change by at most one at a step, checks the balanced placements by kernel reduction, and proves that the two exceptional orientations require opposite sides of the barrier.

From this directory, with the pinned Lean toolchain and its `leanchecker` executable available, run:

```sh
lean -j1 --trust=0 -DwarningAsError=true -o FacetCounterexample.olean FacetCounterexample.lean
LEAN_PATH=. LEAN_NUM_THREADS=1 leanchecker -v FacetCounterexample
```

The finite checks use `decide +kernel`; the printed dependencies of the final theorems contain only `propext`, `Classical.choice` and `Quot.sound`. No solver, Mathlib package or Python run is needed for the Lean proof. Checking the encoded proposition is distinct from checking its correspondence with the original question. The latter can be inspected in the definitions and the coordinate conversion below. The separate [LaTeX note](proof.tex) presents the elementary argument.

## Optional computational cross-check

The proof above needs no computation. Running `python3 verify.py` with Python 3.8 or later uses only the standard library. It constructs the actual vertex sets of all 1,120 four-faces, tests disjointness from $S$, and joins distinct surviving faces exactly when the intersection has eight vertices. This gives 214 survivors and 1,064 adjacencies. The two components have 107 faces apiece, each realizing exactly 69 of 70 orientations; they omit different orientations.

The script uses the low four bits for $u$ and the high four for $v$, so the normalized deletion list is

    30, 45, 51, 75, 85, 102, 120, 135, 153, 170, 180, 204, 210, 225, 240.

The original search used a different but isometric labeling. With bits numbered from zero starting at the least significant bit, permute the old bits into new positions 0 through 7 in order $(1,2,3,4,6,5,0,7)$, then flip the four new right bits. This sends the original deleted set

    0, 9, 36, 51, 66, 85, 111, 120, 135, 144, 170, 189, 204, 219, 246

to the normalized one. Equivalently, on an original face the invariant $h$ counts fixed coordinates where its value differs from the corresponding bit of the integer 225. The exceptional original free-axis masks 30 and 225 correspond to normalized masks 15 and 240.

## Contributions and status

Lee initiated and directed this project and requested independent verification. AI assistants carried out the core mathematical search, proof, formalization, and computational cross-checks. A computational search for two separated classes of absent four-coordinate assignments produced the original set. A coordinate permutation and bit flips exposed the construction above. The solver and its search assumptions are not premises of the proof. The enumeration is a separate check. This work has not been peer reviewed, and no claim of priority is made. It does not decide the special case of squares in all dimensions.

