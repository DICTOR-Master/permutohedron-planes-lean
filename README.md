# Planes Through the Centre of the Permutohedron: Faces, Vacuus Plates and Their Count, in Lean

Lean 4 (v4.37.0-rc1; Mathlib at the commit pinned in `lakefile.toml`) proofs about the permutohedron for DICTO's
paper #120, *The Vacuus and the Resonus: Form and Emptiness in the Planes of Polyhedra* (Version 2, DICTO DOI:
10.5281/zenodo.24581549; all versions 10.5281/zenodo.24521888), and paper #105, *DICTO 1:2 Truncated Octahedron: The 4D
Vacuus of the Permutohedron* (doi:10.5281/zenodo.24121177, Theorem 3): its faces from ordered partitions are exposed, of
dimension `n - m`, and every nonempty exposed face is one of them; the plane through the centre and each ridge (Theorem 3
(i)); when two ridges share that plane (Theorem 3 (ii)); the number of such planes (Theorem 3 (iii), OEIS A402191), for
all ridges (nonempty exposed faces of dimension `n - 3`, `n ≥ 3`); which plates are resonance hyperplanes (Theorem 3
(iv)); that no plate is a mirror `xᵢ = xⱼ` of the braid arrangement (Theorem 3 (v)); and the planes through the centre
parallel to the facets, their number, and which of them pass through ridges. Statements: `Challenge.lean`;
proofs: `Solution.lean` from the library `PermFaces/`, which uses TauCeti's formalization of Rado's theorem (three files
copied unchanged except import paths into `Vendor/TauCeti/`; see `NOTICE`). Description and sources: `formalization.yaml`.
`CLAIMS.md` maps every claim of the paper treated here to the theorems that prove it.

Version 2 (22 December 2026) adds Theorem 3 (v) of #120, so that all five parts of Theorem 3 are stated (part (iv) in the form of `formalization.yaml`, fidelity (8)):
`permPlate_ne_braidMirror` (the plate of each ridge is not the mirror `xᵢ = xⱼ`, `i ≠ j`) and
`braidMirror_not_mem_plateSet` (no plate of `plateSet n` is such a mirror), in the new library file
`PermFaces/Mirror.lean`; and `plate_mem_resonusSet_iff` (the plate of a ridge is a Resonus plane exactly when its outer
blocks have equal size), already proved in `PermFaces/Resonus.lean`. The other 33 theorems are unchanged.

Check: `scripts/verify-comparator.sh`. Repository: https://github.com/DICTOR-Master/permutohedron-planes-lean.

## Checks

All 36 compared theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`; the library and
`Solution.lean` use neither `sorry` nor `native_decide`. Version 2 controls (run during development, not part of this repository): three false statements next to Theorem 3 (v)
(the plane `y₀ = 0` for `n = 3` and the plane `y₀ + y₁ = 0` for `n = 4`, both plates, claimed not to be plates; the braid
mirror claimed to be a plate), each with the proof of the true statement, failed to compile.

Submission: https://submit.palomar-registry.org/

With Claude (Anthropic).
