# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
Claims are those of paper #120 (Version 2) treated in this entry (Theorems 3 and 5, and the classical face facts they use)
and of the Challenge header. The permutohedron `P n` is the convex hull of the rearrangements of `(n, …, 1)`; a ridge is
a surjective `key : Fin n → Fin 3` (blocks `B₁, B₂, B₃` of sizes `a, b, c`); faces are exposed faces (`IsExposed`).

- Classical (Ziegler, Example 0.10): the face of an ordered partition into m blocks is an exposed face of dimension n - m :: structure :: flagFace_isExposed, finrank_vectorSpan_flagFace :: quantified over every n, m and every surjective key
- Classical (Rado; Ziegler): the facet of a proper nonempty set S is exposed, with directions dirs S and dimension n - 2 :: structure :: facet_isExposed, vectorSpan_facet, finrank_vectorSpan_facet :: quantified over every n and every proper nonempty S
- Classical (Ziegler, Example 0.10): every nonempty exposed face is the face of an ordered partition, with k blocks when its dimension is n - k; the ridges are the three-block faces and the facets the faces of one set :: classification :: exposed_eq_flagFace, exposed_eq_flagFace_of_finrank, ridge_eq_flagFace, facet_eq_facet :: quantified over every nonempty exposed face of P n, defined without partitions
- Theorem 3 (i): the Vacuus plate of the ridge (B₁, B₂, B₃) is {y : sum y = 0, c(a+b) sum over B₁ + a(b+c) sum over B₃ = 0} :: structure :: span_centred_ridge :: the span of the centred ridge equals the plate, for every n and every ridge
- Theorem 3 (ii): two ridges have the same plate exactly when they are equal or reverses, or both have a = c and the same pair {B₁ ∪ B₃, B₂} :: classification :: plate_eq_iff :: an iff over every pair of ridges, every n
- Theorem 3 (iii): the number of plates is A402191(n), the sum of n!/(a! b! c!) over a < c plus T(n), for every n >= 3; also counted as the planes through the centre and all nonempty exposed faces of dimension n - 3 :: classification :: card_plateSet, plateSet_eq_ridge_planes, card_ridge_planes :: the closed formula for every n >= 3, not only computed values
- The plate counts 3, 15, 65, 225, 770, 2443 for n = 3 to 8 (#120, Section 6) :: example :: plates_three, plates_four, plates_five, plates_six, plates_seven, plates_eight :: values of the general formula card_plateSet, stated separately
- Theorem 3 (iv): which plates are resonance hyperplanes; all resonance hyperplanes are plates for n odd, all but 2^(n-2) for n even :: classification :: dirs_eq_plate_iff, plate_mem_resonusSet_iff, resonusSet_subset_plateSet_of_odd, card_resonus_diff_plate_even :: the Resonus plane of S is the plate of a ridge exactly when the ridge has a = c and S is its middle block or the complement (an iff over every ridge and every set S); the plate of a ridge is a Resonus plane exactly when a = c; with the inclusion and the count for every n >= 3; the paper's wording 'splits with a part of even size' is not stated literally (that every split with an even part gives a plate needs a ridge built from it, which no compared theorem does)
- Theorem 3 (v): for n >= 3 no plate is a mirror x_i = x_j of the braid arrangement :: impossibility :: permPlate_ne_braidMirror, braidMirror_not_mem_plateSet :: quantified over every n, every ridge and every pair i ≠ j
- Theorem 5: two facets have the same facet-parallel plane through the centre exactly when their sets are equal or complementary :: classification :: dirs_eq_iff, vectorSpan_facet_eq_iff :: an iff over every pair of proper nonempty sets, every n
- Theorem 5: the Resonus of the permutohedron has 2^(n-1) - 1 planes; each is the plane of a nonempty facet, of dimension n - 2 :: classification :: card_resonusSet, resonus_parallel :: the count for every n and the description for every Resonus plane
- The Resonus counts 3, 7, 15, 31, 63, 127 for n = 3 to 8 (#120, Section 7) :: example :: resonus_three, resonus_four, resonus_five, resonus_six, resonus_seven, resonus_eight :: values of the general count card_resonusSet, stated separately

Not formalised: the type-B results (Theorem 3B: the plates of the signed permutohedron, their number
(5^n − 2·3^n + 1)/2 and that none is a mirror of B_n) and the catalogue of #120 (163 polyhedra, exact counts); the other
theorems of #120.
