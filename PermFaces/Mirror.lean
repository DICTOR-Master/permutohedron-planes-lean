/-
No Vacuus plate of the permutohedron is a mirror of the braid arrangement (#120 Theorem 3 (v)).
DICTO, with Claude (Anthropic). Built on PermFaces.PlateEq, PermFaces.Coincide and PermFaces.Count.
-/
module

public import PermFaces.Count

@[expose] public section

/-!
# No plate is a mirror

The mirror `xᵢ = xⱼ` of the braid arrangement, inside the sum-zero space, is `braidMirror i j`
(`{y | ∑ y = 0 ∧ y i = y j}`). It is `plateOf (mirrorWt i j)` with weights `1` at `i`, `-1` at `j`, `0` elsewhere
(`braidMirror_eq_plateOf`).
* `permPlate_ne_braidMirror` (**#120 Theorem 3 (v)**, each ridge): if the plate of a ridge were `braidMirror i j`, the
  mirror weights would be an affine image `l·wt + m` of the plate weights (`affine_of_plateOf_le`). The three mirror values
  `1, -1, 0` then force `{i}` and `{j}` to be blocks of the ridge, the third block holding every other coordinate, and
  `wt i + wt j = 2 wt k` for a third coordinate `k`. With the plate weights `c(a+b)`, `0`, `a(b+c)` each of the six
  placements fails: `c(a+b) + a(b+c) = 0`, `2a = 2(a+1)` or `2c = 2(c+1)`.
* `braidMirror_not_mem_plateSet`: no plate of `plateSet n` is a braid mirror.
-/

open Finset

namespace PermFaces

variable {n : ℕ}

/-- The mirror `xᵢ = xⱼ` of the braid arrangement, as a hyperplane of the sum-zero space. -/
def braidMirror (i j : Fin n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {y | ∑ k, y k = 0 ∧ y i = y j}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · simp [Finset.sum_add_distrib, hx1, hy1]
    · simp [hx2, hy2]
  zero_mem' := by simp
  smul_mem' := by
    rintro t y ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show ∑ k, t * y k = 0
      rw [← Finset.mul_sum, h1, mul_zero]
    · show t * y i = t * y j
      rw [h2]

/-- The weights of the mirror: `1` at `i`, `-1` at `j`, `0` elsewhere. -/
def mirrorWt (i j : Fin n) : Fin n → ℝ := Pi.single i 1 - Pi.single j 1

theorem dotL_mirrorWt (i j : Fin n) (y : Fin n → ℝ) : dotL (mirrorWt i j) y = y i - y j := by
  simp [dotL, mirrorWt, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem braidMirror_eq_plateOf {i j : Fin n} : braidMirror i j = plateOf (mirrorWt i j) := by
  ext y
  simp only [plateOf, Submodule.mem_inf, LinearMap.mem_ker, dotL_mirrorWt]
  have e1 : dotL (fun _ => (1 : ℝ)) y = ∑ k, y k := by simp [dotL]
  rw [e1, sub_eq_zero]; rfl

theorem mirrorWt_left {i j : Fin n} (hij : i ≠ j) : mirrorWt i j i = 1 := by
  simp [mirrorWt, hij]

theorem mirrorWt_right {i j : Fin n} (hij : i ≠ j) : mirrorWt i j j = -1 := by
  simp [mirrorWt, hij.symm]

theorem mirrorWt_other {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) : mirrorWt i j k = 0 := by
  simp [mirrorWt, hi, hj]

/-- A block `{x}`: if every other coordinate has another key, the block of `key x` has size one. -/
theorem sz_singleton {key : Fin n → Fin 3} {x : Fin n} (h : ∀ y, y ≠ x → key y ≠ key x) : sz key (key x) = 1 := by
  have hb : block key (key x) = {x} := by
    ext y; simp only [block, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hy; by_contra hne; exact h y hne hy
    · rintro rfl; rfl
  simp [sz, hb]

/-- **#120 Theorem 3 (v), each ridge.** The Vacuus plate of a ridge is not a mirror `xᵢ = xⱼ` of the braid arrangement. -/
theorem permPlate_ne_braidMirror {key : Fin n → Fin 3} (hk : Function.Surjective key) {i j : Fin n} (hij : i ≠ j) :
    permPlate (block key 0) (block key 1) (block key 2) ≠ braidMirror i j := by
  intro h
  rw [permPlate_eq_plateOf_wt, braidMirror_eq_plateOf] at h
  obtain ⟨l, m, hlm⟩ := affine_of_plateOf_le h.le
  have ei : l * wt key i + m = 1 := by rw [← hlm, mirrorWt_left hij]
  have ej : l * wt key j + m = -1 := by rw [← hlm, mirrorWt_right hij]
  have ek : ∀ k, k ≠ i → k ≠ j → l * wt key k + m = 0 := fun k hi hj => by rw [← hlm, mirrorWt_other hi hj]
  -- the three keys at `i`, `j` and any other coordinate are pairwise distinct
  have hkij : key i ≠ key j := by
    intro e; have : wt key i = wt key j := by rw [wt_eq_W, wt_eq_W, e]
    rw [this] at ei; linarith
  have hki : ∀ k, k ≠ i → k ≠ j → key k ≠ key i := by
    intro k hi hj e; have : wt key k = wt key i := by rw [wt_eq_W, wt_eq_W, e]
    have := ek k hi hj; rw [‹wt key k = wt key i›] at this; linarith
  have hkj : ∀ k, k ≠ i → k ≠ j → key k ≠ key j := by
    intro k hi hj e; have : wt key k = wt key j := by rw [wt_eq_W, wt_eq_W, e]
    have := ek k hi hj; rw [‹wt key k = wt key j›] at this; linarith
  -- `{i}` and `{j}` are blocks
  have si : sz key (key i) = 1 := sz_singleton fun y hy => by
    by_cases hyj : y = j
    · subst hyj; exact hkij.symm
    · exact hki y hy hyj
  have sj : sz key (key j) = 1 := sz_singleton fun y hy => by
    by_cases hyi : y = i
    · subst hyi; exact hkij
    · exact hkj y hyi hy
  -- a third coordinate
  obtain ⟨b, hbi, hbj⟩ : ∃ b : Fin 3, b ≠ key i ∧ b ≠ key j := by
    revert hkij; generalize key i = p; generalize key j = q; revert p q; decide
  obtain ⟨k, hkb⟩ := hk b
  have hk_i : k ≠ i := by rintro rfl; exact hbi hkb.symm
  have hk_j : k ≠ j := by rintro rfl; exact hbj hkb.symm
  -- the mirror's middle value `0` sits halfway: `wt i + wt j = 2 wt k`
  have hl : l ≠ 0 := by rintro rfl; linarith
  have hmid : wt key i + wt key j = 2 * wt key k := by
    have := ek k hk_i hk_j
    have h3 : l * (wt key i + wt key j - 2 * wt key k) = 0 := by linear_combination ei + ej - 2 * this
    linarith [(mul_eq_zero.1 h3).resolve_left hl]
  have pa := sz_pos hk 0; have pb := sz_pos hk 1; have pc := sz_pos hk 2
  rw [wt_eq_W, wt_eq_W, wt_eq_W, hkb] at hmid
  rcases fin3_perm (key i) (key j) b hkij hbi.symm hbj.symm with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rw [e1] at si <;> rw [e2] at sj <;> rw [e1, e2, e3] at hmid <;>
    simp only [W_zero, W_one, W_two, si, sj] at hmid <;> nlinarith

/-- **#120 Theorem 3 (v).** No Vacuus plate of the permutohedron is a mirror `xᵢ = xⱼ` of the braid arrangement. -/
theorem braidMirror_not_mem_plateSet {i j : Fin n} (hij : i ≠ j) : braidMirror i j ∉ plateSet n := by
  rintro ⟨key, hk, h⟩
  exact permPlate_ne_braidMirror hk hij h

end PermFaces
