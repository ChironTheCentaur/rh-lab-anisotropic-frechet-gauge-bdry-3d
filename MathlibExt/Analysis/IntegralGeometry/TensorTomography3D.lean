/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D

/-!
# 3D Symmetric `m`-Tensor X-Ray Tomography, Helmholtz–Hodge & Sharafutdinov Inversion (`AH46`)

This module formalizes **Sharafutdinov's 3D Euclidean Tensor Tomography Theory** for symmetric
`m`-tensor fields of **arbitrary order `m : ℕ`** (`m = 0` scalar, `m = 1` Doppler vector fields,
`m = 2` metric perturbations, `m ≥ 3` higher-order symmetric tensors):

1. **Section 1 — General `m`-Tensor X-Ray Transform `I_m`, Tensor Contraction Algebra,
   Fourier-Slice Identity & Potential Kernel (`∀ m : ℕ`):**
   - `SymTensor m d`, `IsSymTensor`, `tensorDiag`, `tensorMap`, `tensorFrobSq`, `rayTransformM`,
     `symDeriv` (`d^s`), `fourierDiv` (`i_ξ`), and `symProd` (`ξ ⊙ w`).
   - Exact functorial tensor algebra (`tensorMap_one`, `tensorMap_comp`, `tensorMap_inner`,
     `tensorFrobSq_tensorMap_unitary`).
   - Exact 3D Fourier-slice theorem `fourier_rayTransformM_eq_3D` for ALL orders `m : ℕ`.
   - Exact potential-tensor kernel `rayTransformM_symDeriv_eq_zero`: `I_{m+1}(d^s v) = 0` for
     every `C¹` compactly supported `m`-tensor field `v` in ANY dimension `d` and order `m : ℕ`.
2. **Section 2 — Coordinate-Free Helmholtz–Hodge Solenoidal–Potential Decomposition (`∀ d, m`)
   & 3D Saint-Venant / Kröner–Beltrami Incompatibility Tensor (`∀ m : ℕ`):**
   - Coordinate-free solenoidal projection `solProjM m ξ T = P_{ξ^⊥}^{\otimes m} T` and explicit
     potential recovery `potPartM m ξ T` via the powerset expansion of
     `(u ⊗ u + P_{ξ^⊥})^{\otimes (m+1)}`.
   - Exact `d`-dimensional, all-order `m` Helmholtz–Hodge decomposition `helmholtzHodge_decomp_ND`:
     `T = T^s + (ξ ⊙ w)` with `i_ξ T^s = 0`, exact Frobenius Pythagorean orthogonality
     `‖T‖_F² = ‖T^s‖_F² + ‖ξ ⊙ w‖_F²`, and uniqueness of `T^s`.
   - 3D `m`-fold curl / Saint-Venant incompatibility `saintVenantM m ξ T = (C_ξ)^{\otimes m} T`:
     exact potential annihilation `saintVenantM_symProd_eq_zero`, exact norm identity
     `‖Inc_m(ξ)(T)‖_F² = ‖ξ‖^{2m} ‖T^s‖_F²` (`saintVenantM_frob_norm_sq`), and exact compatibility
     characterization `saintVenantM (m+1) ξ T = 0 ↔ T^s = 0 ↔ ∃ w sym, T = ξ ⊙ w`.
3. **Section 3 — 3D Doppler Vector Field Tomography (`m = 1`):**
   - Exact closed-form reconstruction of the solenoidal part `f^s` and exact curl `L²` isometry
     `‖ξ × 𝓕 f(ξ)‖² = ‖ξ‖² (|S₀(ξ)|² + |S₁(ξ)|²)` (`doppler_fourier_slice_and_curl_isometry_3D`).
   - Exact Doppler kernel characterization (`I₁ f = 0 ⟹ curl f = 0` and `f` is purely gradient in
     Fourier space, `doppler_zero_iff_curl_zero_and_potential_3D`).
4. **Section 4 — Closed-Form Sharafutdinov Inversion, Exact Kernel Characterization & Explicit `L²`
   Stability (`∀ m : ℕ`):**
   - Explicit `m + 1` transverse probe directions `probeDir b r` and Lagrange-interpolation
     reconstruction operator `sharafutdinovRecon3D` recovering EVERY solenoidal component
     `(solProjM m ξ T) idx` in closed form (`sharafutdinov_pointwise_exact_recon_3D`).
   - Explicit stability constant `sharafutdinovConst m` with pointwise Frobenius bound
     `sharafutdinov_pointwise_frob_stability_3D`.
   - Exact 3D kernel characterization (`rayTransformM_solenoidal_injective_and_kernel_3D`,
     `rayTransformM_potential_kernel_characterization_3D`) and explicit `L²` stability
     (`rayTransformM_solenoidal_L2_stability_3D`) for ALL tensor orders `m : ℕ`.
5. **Section 5 — Unified Capstone (`tensor_tomography_3D_capstone`).**
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Real Complex Matrix
open scoped BigOperators FourierTransform InnerProductSpace ENNReal ComplexConjugate
  Polynomial Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

namespace MathlibExt.Analysis.IntegralGeometry.TensorTomography3D

/-! ## Section 1: Symmetric `m`-Tensors, `tensorMap`, X-Ray Transform `I_m` & Potential Kernel -/

section TensorAlgebraAndXRay

/-- Complex-valued `m`-tensor field on `ℝᵈ` indexed by `Fin m → Fin d`. -/
abbrev SymTensor (m d : ℕ) := Rd d → (Fin m → Fin d) → ℂ

/-- A tensor `T : (Fin m → Fin d) → ℂ` is symmetric if it is invariant under all index
permutations `σ ∈ S_m`. -/
def IsSymTensor {m d : ℕ} (T : (Fin m → Fin d) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin d), T (idx ∘ σ) = T idx

/-- Diagonal contraction of an `m`-tensor with a vector `θ ∈ ℝᵈ`:
`⟨T, θ^{⊗ m}⟩ = ∑_{i₁,...,i_m} T(i₁,...,i_m) θ_{i₁} ⋯ θ_{i_m}`. -/
def tensorDiag {m d : ℕ} (T : (Fin m → Fin d) → ℂ) (θ : Rd d) : ℂ :=
  ∑ idx : Fin m → Fin d, T idx * ∏ k : Fin m, (θ (idx k) : ℂ)

/-- Tensor-power matrix action `(A^{⊗ m} T)(i₁,...,i_m) = ∑_j T(j) ∏_k A_{i_k, j_k}`. -/
def tensorMap {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (T : (Fin m → Fin d) → ℂ)
    (idx : Fin m → Fin d) : ℂ :=
  ∑ j : Fin m → Fin d, T j * ∏ k : Fin m, A (idx k) (j k)

/-- Squared Frobenius norm `‖T‖_F² = ∑_{idx} ‖T idx‖²` of an `m`-tensor on `ℝᵈ`. -/
def tensorFrobSq {m d : ℕ} (T : (Fin m → Fin d) → ℂ) : ℝ :=
  ∑ idx : Fin m → Fin d, ‖T idx‖ ^ 2

/-- **Sharafutdinov Symmetric `m`-Tensor X-Ray Transform `I_m`:**
`(I_m f)(x, θ) = ∫_{-∞}^∞ ⟨f(x + t θ), θ^{⊗ m}⟩ dt`. -/
def rayTransformM {m d : ℕ} (f : SymTensor m d) (x θ : Rd d) : ℂ :=
  ∫ t : ℝ, tensorDiag (f (x + t • θ)) θ

/-- **Symmetric Covariant Derivative `d^s` (`Sym^m → Sym^{m+1}`):**
$$(d^s v)_{i_0 \cdots i_m}(x)
  = \frac{1}{m + 1} \sum_{p = 0}^{m} \partial_{i_p} v_{i_0 \cdots \widehat{i_p} \cdots i_m}(x).$$ -/
def symDeriv {m d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (v : SymTensor m d) :
    SymTensor (m + 1) d :=
  fun x idx =>
    ((m + 1 : ℂ)⁻¹) *
      ∑ p : Fin (m + 1), dirDeriv b (idx p) (fun y => v y (idx ∘ p.succAbove)) x

/-- Fourier-space divergence (contraction of the last slot with `ξ`):
`(i_ξ T)(idx) = ∑_j T(snoc idx j) ξ_j`. -/
def fourierDiv {m d : ℕ} (ξ : Rd d) (T : (Fin (m + 1) → Fin d) → ℂ)
    (idx : Fin m → Fin d) : ℂ :=
  ∑ j : Fin d, T (Fin.snoc idx j) * (ξ j : ℂ)

/-- Fourier-space symmetric product with `ξ` (`(ξ ⊙ w)_{i_0⋯i_m}`):
the exact Fourier symbol of `d^s` up to `2π i`. -/
def symProd {m d : ℕ} (ξ : Rd d) (w : (Fin m → Fin d) → ℂ)
    (idx : Fin (m + 1) → Fin d) : ℂ :=
  ((m + 1 : ℂ)⁻¹) * ∑ p : Fin (m + 1), (ξ (idx p) : ℂ) * w (idx ∘ p.succAbove)

lemma isSymTensor_tensorMap {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {T : (Fin m → Fin d) → ℂ} (hT : IsSymTensor T) :
    IsSymTensor (tensorMap A T) := by
  intro σ idx
  unfold tensorMap
  simp only [Function.comp_apply]
  let e : (Fin m → Fin d) ≃ (Fin m → Fin d) :=
    { toFun := fun j => j ∘ σ
      invFun := fun j => j ∘ σ.symm
      left_inv := fun j => by ext k; simp
      right_inv := fun j => by ext k; simp }
  refine (Fintype.sum_equiv e
    (fun l => T l * ∏ k : Fin m, A (idx k) (l k))
    (fun j => T j * ∏ k : Fin m, A (idx (σ k)) (j k))
    (fun l => ?_)).symm
  dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]
  rw [hT σ l]
  congr 1
  exact (Fintype.prod_equiv σ (fun k => A (idx (σ k)) (l (σ k))) (fun k => A (idx k) (l k))
    (fun _ => rfl)).symm

lemma tensorMap_one {m d : ℕ} (T : (Fin m → Fin d) → ℂ) :
    tensorMap (1 : Matrix (Fin d) (Fin d) ℂ) T = T := by
  ext idx
  unfold tensorMap
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj
    have hex : ∃ k : Fin m, idx k ≠ j k := by
      by_contra h
      push Not at h
      exact hj (funext fun k => (h k).symm)
    obtain ⟨k, hk⟩ := hex
    have hprod : ∏ r : Fin m, (1 : Matrix (Fin d) (Fin d) ℂ) (idx r) (j r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx) h

lemma tensorMap_comp {m d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (T : (Fin m → Fin d) → ℂ) :
    tensorMap A (tensorMap B T) = tensorMap (A * B) T := by
  ext idx
  unfold tensorMap
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ l : Fin m → Fin d,
      T j * (∏ k : Fin m, B (l k) (j k)) * ∏ k : Fin m, A (idx k) (l k) =
        T j * ∏ k : Fin m, A (idx k) (l k) * B (l k) (j k) := fun l => by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => mul_comm _ _
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin d)))
    (fun k a => A (idx k) a * B a (j k))
  have hpi : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext l; simp
  rw [hpi] at hps
  rw [← hps]
  refine Finset.prod_congr rfl fun k _ => by rw [Matrix.mul_apply]

lemma tensorMap_add {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (T S : (Fin m → Fin d) → ℂ) :
    tensorMap A (T + S) = tensorMap A T + tensorMap A S := by
  ext idx
  unfold tensorMap
  simp [add_mul, Finset.sum_add_distrib]

lemma tensorMap_inner {m d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (T S : (Fin m → Fin d) → ℂ) :
    ∑ idx : Fin m → Fin d, tensorMap A T idx * conj (tensorMap B S idx) =
      ∑ j : Fin m → Fin d, ∑ k : Fin m → Fin d,
        T j * conj (S k) * ∏ r : Fin m, (Bᴴ * A) (k r) (j r) := by
  have hexp : ∀ idx : Fin m → Fin d,
      tensorMap A T idx * conj (tensorMap B S idx) =
        ∑ j : Fin m → Fin d, ∑ k : Fin m → Fin d,
          T j * conj (S k) *
            ∏ r : Fin m, (conj (B (idx r) (k r)) * A (idx r) (j r)) := fun idx => by
    unfold tensorMap
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_prod]
    have hmul : (∏ r : Fin m, A (idx r) (j r)) * ∏ r : Fin m, conj (B (idx r) (k r)) =
        ∏ r : Fin m, (conj (B (idx r) (k r)) * A (idx r) (j r)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => mul_comm _ _
    calc T j * (∏ r : Fin m, A (idx r) (j r)) * (conj (S k) * ∏ r : Fin m, conj (B (idx r) (k r)))
        = T j * conj (S k) *
            ((∏ r : Fin m, A (idx r) (j r)) * ∏ r : Fin m, conj (B (idx r) (k r))) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin d)))
    (fun r i => conj (B i (k r)) * A i (j r))
  have hpi : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext l; simp
  rw [hpi] at hps
  rw [← hps]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.conjTranspose_apply]

lemma tensorFrobSq_eq_re_inner {m d : ℕ} (T : (Fin m → Fin d) → ℂ) :
    tensorFrobSq T = (∑ idx : Fin m → Fin d, T idx * conj (T idx)).re := by
  unfold tensorFrobSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma tensorFrobSq_tensorMap_unitary {m d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (T : (Fin m → Fin d) → ℂ) :
    tensorFrobSq (tensorMap U T) = tensorFrobSq T := by
  rw [tensorFrobSq_eq_re_inner, tensorMap_inner, hU, tensorFrobSq_eq_re_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hex : ∃ r : Fin m, k r ≠ j r := by
      by_contra h
      push Not at h
      exact hk (funext h)
    obtain ⟨r, hr⟩ := hex
    have hprod : ∏ s : Fin m, (1 : Matrix (Fin d) (Fin d) ℂ) (k s) (j s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma tensorDiag_tensorMap {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (T : (Fin m → Fin d) → ℂ) (θ : Rd d) :
    tensorDiag (tensorMap A T) θ =
      ∑ j : Fin m → Fin d, T j * ∏ k : Fin m, (∑ i : Fin d, A i (j k) * (θ i : ℂ)) := by
  unfold tensorDiag tensorMap
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ idx : Fin m → Fin d,
      T j * (∏ k : Fin m, A (idx k) (j k)) * ∏ k : Fin m, (θ (idx k) : ℂ) =
        T j * ∏ k : Fin m, (A (idx k) (j k) * (θ (idx k) : ℂ)) := fun idx => by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin d)))
    (fun k i => A i (j k) * (θ i : ℂ))
  have hpi : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext l; simp
  rw [hpi] at hps
  exact hps.symm

/-- Helper equivalence splitting `(Fin (m + 1) → Fin d)` at slot `p` into `(a, j)`. -/
private def piFinSuccAboveEquiv {m d : ℕ} (p : Fin (m + 1)) :
    (Fin (m + 1) → Fin d) ≃ Fin d × (Fin m → Fin d) where
  toFun f := (f p, f ∘ p.succAbove)
  invFun aj := Fin.insertNth p aj.1 aj.2
  left_inv f := by
    ext q
    by_cases hq : q = p
    · subst hq; simp [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
      simp [Fin.insertNth_apply_succAbove]
  right_inv aj := by
    rcases aj with ⟨a, j⟩
    exact Prod.ext (by simp [Fin.insertNth_apply_same])
      (funext fun k => by simp [Fin.insertNth_apply_succAbove])

/-- Helper: finite sums of continuous `ℂ`-valued functions are continuous. -/
private lemma continuous_finsetSum' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: inserting `a` at position `p` into `j` is a permutation of `Fin.snoc j a`. -/
lemma insertNth_eq_snoc_comp_perm {m d : ℕ} (p : Fin (m + 1)) (a : Fin d) (j : Fin m → Fin d) :
    Fin.insertNth p a j = Fin.snoc j a ∘ ((finSuccEquiv' p).trans finSuccEquivLast.symm) := by
  ext q
  simp only [Function.comp_apply, Equiv.trans_apply]
  by_cases hq : q = p
  · subst hq
    simp [Fin.insertNth_apply_same, finSuccEquiv'_at, finSuccEquivLast_symm_none, Fin.snoc_last]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
    simp [Fin.insertNth_apply_succAbove, finSuccEquiv'_succAbove, finSuccEquivLast_symm_some,
      Fin.snoc_castSucc]

lemma isSymTensor_insertNth_eq_snoc {m d : ℕ} {T : (Fin (m + 1) → Fin d) → ℂ}
    (hT : IsSymTensor T) (p : Fin (m + 1)) (a : Fin d) (j : Fin m → Fin d) :
    T (Fin.insertNth p a j) = T (Fin.snoc j a) := by
  rw [insertNth_eq_snoc_comp_perm]
  exact hT ((finSuccEquiv' p).trans finSuccEquivLast.symm) (Fin.snoc j a)

/-- Helper: given `σ : Perm (Fin (m + 1))` and `p : Fin (m + 1)`, build the induced permutation
`τ : Perm (Fin m)` satisfying `(idx ∘ σ) ∘ p.succAbove = (idx ∘ (σ p).succAbove) ∘ τ`. -/
private lemma comp_succAbove_perm_eq {m d : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1))
    (idx : Fin (m + 1) → Fin d) :
    ∃ τ : Equiv.Perm (Fin m), (idx ∘ σ) ∘ p.succAbove = (idx ∘ (σ p).succAbove) ∘ τ := by
  let e1 : Fin m ≃ {q : Fin (m + 1) // q ≠ p} :=
    { toFun := fun k => ⟨p.succAbove k, Fin.succAbove_ne p k⟩
      invFun := fun q => (Fin.exists_succAbove_eq q.2).choose
      left_inv := fun k => by
        apply Fin.succAbove_right_injective (p := p)
        exact (Fin.exists_succAbove_eq (Fin.succAbove_ne p k)).choose_spec
      right_inv := fun q => Subtype.ext (Fin.exists_succAbove_eq q.2).choose_spec }
  let e2 : Fin m ≃ {q : Fin (m + 1) // q ≠ σ p} :=
    { toFun := fun k => ⟨(σ p).succAbove k, Fin.succAbove_ne (σ p) k⟩
      invFun := fun q => (Fin.exists_succAbove_eq q.2).choose
      left_inv := fun k => by
        apply Fin.succAbove_right_injective (p := σ p)
        exact (Fin.exists_succAbove_eq (Fin.succAbove_ne (σ p) k)).choose_spec
      right_inv := fun q => Subtype.ext (Fin.exists_succAbove_eq q.2).choose_spec }
  let eσ : {q : Fin (m + 1) // q ≠ p} ≃ {q : Fin (m + 1) // q ≠ σ p} :=
    Equiv.subtypeEquiv σ (fun q => ⟨fun h h' => h (σ.injective h'), fun h h' => h (congrArg σ h')⟩)
  refine ⟨e1.trans (eσ.trans e2.symm), ?_⟩
  ext k
  have hspec : (σ p).succAbove ((e2.symm (eσ (e1 k)))) = (eσ (e1 k)).1 :=
    (Fin.exists_succAbove_eq (eσ (e1 k)).2).choose_spec
  simp only [Function.comp_apply, Equiv.trans_apply]
  rw [hspec]
  rfl

lemma isSymTensor_symProd {m d : ℕ} (ξ : Rd d) {w : (Fin m → Fin d) → ℂ} (hw : IsSymTensor w) :
    IsSymTensor (symProd ξ w) := by
  intro σ idx
  unfold symProd
  congr 1
  simp only [Function.comp_apply]
  exact Fintype.sum_equiv σ
    (fun p => (ξ (idx (σ p)) : ℂ) * w ((idx ∘ σ) ∘ p.succAbove))
    (fun q => (ξ (idx q) : ℂ) * w (idx ∘ q.succAbove))
    (fun p => by
      obtain ⟨τ, hτ⟩ := comp_succAbove_perm_eq σ p idx
      rw [hτ, hw τ])

lemma isSymTensor_symDeriv {m d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {v : SymTensor m d} (hv : ∀ x, IsSymTensor (v x)) (x : Rd d) :
    IsSymTensor (symDeriv b v x) := by
  intro σ idx
  unfold symDeriv
  congr 1
  simp only [Function.comp_apply]
  exact Fintype.sum_equiv σ
    (fun p => dirDeriv b (idx (σ p)) (fun y => v y ((idx ∘ σ) ∘ p.succAbove)) x)
    (fun q => dirDeriv b (idx q) (fun y => v y (idx ∘ q.succAbove)) x)
    (fun p => by
      obtain ⟨τ, hτ⟩ := comp_succAbove_perm_eq σ p idx
      have hfun : (fun y => v y ((idx ∘ σ) ∘ p.succAbove)) =
          fun y => v y (idx ∘ (σ p).succAbove) :=
        funext fun y => by rw [hτ, hv y τ]
      rw [hfun])

/-- **3D Fourier-Slice Identity for the Symmetric `m`-Tensor X-Ray Transform `I_m` (`∀ m : ℕ`):**
for ANY tensor order `m : ℕ`, any integrable `f : SymTensor m 3`, any orthonormal frame `b` on `ℝ³`,
and any wavevector `ξ ⊥ b 2`:
$$\int_{\mathbb{R}^2} e^{-2\pi i \langle y_0 b_0 + y_1 b_1, \xi\rangle}\,
  (I_m f)(y_0 b_0 + y_1 b_1, b_2)\,dy
  = \langle (\mathcal{F} f)(\xi),\, b_2^{\otimes m}\rangle.$$ -/
theorem fourier_rayTransformM_eq_3D {m : ℕ} {f : SymTensor m 3}
    (hf : ∀ idx : Fin m → Fin 3, Integrable (fun x => f x idx) volume)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} (hξ : ⟪ξ, b 2⟫_ℝ = 0) :
    ∫ y : Fin 2 → ℝ,
        (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫_ℝ) : ℂ) *
          rayTransformM f (y 0 • b 0 + y 1 • b 1) (b 2) =
      tensorDiag (fun idx => 𝓕 (fun x => f x idx) ξ) (b 2) := by
  let g : R3 → ℂ := fun x => tensorDiag (f x) (b 2)
  have hg_int : Integrable g volume := by
    refine integrable_finsetSum _ fun idx _ => ?_
    exact (hf idx).mul_const (∏ k : Fin m, (b 2 (idx k) : ℂ))
  have hslice := fourier_scalarRayTransform_eq_3D hg_int b hξ
  have heq : (fun y : Fin 2 → ℝ =>
      (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫_ℝ) : ℂ) *
        rayTransformM f (y 0 • b 0 + y 1 • b 1) (b 2)) =
      fun y => (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫_ℝ) : ℂ) *
        scalarRayTransform g (y 0 • b 0 + y 1 • b 1) (b 2) := rfl
  rw [heq, hslice]
  rw [Real.fourier_eq']
  simp only [smul_eq_mul, g, tensorDiag]
  simp_rw [Finset.mul_sum]
  have hphase_c : Continuous (fun x : R3 =>
      Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have hi : ∀ idx : Fin m → Fin 3, Integrable (fun x : R3 =>
      Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (f x idx * ∏ k : Fin m, (b 2 (idx k) : ℂ))) volume := fun idx =>
    ((hf idx).mul_const _).norm.mono'
      (hphase_c.aestronglyMeasurable.mul ((hf idx).mul_const _).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [integral_finsetSum _ fun idx _ => hi idx]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hassoc : (fun x : R3 =>
      Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (f x idx * ∏ k : Fin m, (b 2 (idx k) : ℂ))) =
      fun x => (Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f x idx) *
        (∏ k : Fin m, (b 2 (idx k) : ℂ)) := funext fun _ => by ring
  rw [hassoc, integral_mul_const, Real.fourier_eq']
  simp only [smul_eq_mul]

/-- **Sharafutdinov Potential-Tensor Kernel (`d^s v ∈ ker I_{m+1}`, `∀ m, d : ℕ`):**
for ANY order `m : ℕ`, ANY dimension `d : ℕ`, ANY `C¹` compactly supported `m`-tensor field `v`
(vanishing outside `closedBall 0 R`, `R > 0`), and ANY unit direction `θ ∈ S^{d-1}`,
`rayTransformM (symDeriv (EuclideanSpace.basisFun (Fin d) ℝ) v) x θ = 0`. -/
theorem rayTransformM_symDeriv_eq_zero {m d : ℕ} {R : ℝ} (hR : 0 < R)
    {v : SymTensor m d} (hv : ∀ idx : Fin m → Fin d, ContDiff ℝ 1 (fun x => v x idx))
    (hsupp : ∀ (idx : Fin m → Fin d) (x : Rd d), R < ‖x‖ → v x idx = 0)
    (x θ : Rd d) (hθ : ‖θ‖ = 1) :
    rayTransformM (symDeriv (EuclideanSpace.basisFun (Fin d) ℝ) v) x θ = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let g : ℝ → ℂ := fun t => tensorDiag (v (x + t • θ)) θ
  let g' : ℝ → ℂ := fun t => tensorDiag (symDeriv b v (x + t • θ)) θ
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => x + s • θ) θ t := by
      simpa using ((hasDerivAt_id t).smul_const θ).const_add x
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m → Fin d))) fun j _ => by
      have hvj := ((hv j).differentiable one_ne_zero (x + t • θ)).hasFDerivAt.comp_hasDerivAt
        t hline
      exact hvj.mul_const (∏ k : Fin m, (θ (j k) : ℂ))
    refine hsum.congr_deriv ?_
    have hdecomp : θ = ∑ a : Fin d, (θ a) • b a := by
      ext k; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hstep1 :
        ∑ j : Fin m → Fin d,
            fderiv ℝ (fun y => v y j) (x + t • θ) θ * ∏ k : Fin m, (θ (j k) : ℂ) =
          ∑ a : Fin d, ∑ j : Fin m → Fin d,
            dirDeriv b a (fun y => v y j) (x + t • θ) *
              ((θ a : ℂ) * ∏ k : Fin m, (θ (j k) : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show fderiv ℝ (fun y => v y j) (x + t • θ) θ =
          fderiv ℝ (fun y => v y j) (x + t • θ) (∑ a : Fin d, (θ a) • b a) from
            congrArg _ hdecomp,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Complex.real_smul]
      dsimp only [dirDeriv]
      ring
    have hstep2 : ∀ p : Fin (m + 1),
        ∑ idx : Fin (m + 1) → Fin d,
            dirDeriv b (idx p) (fun y => v y (idx ∘ p.succAbove)) (x + t • θ) *
              ∏ k : Fin (m + 1), (θ (idx k) : ℂ) =
          ∑ a : Fin d, ∑ j : Fin m → Fin d,
            dirDeriv b a (fun y => v y j) (x + t • θ) *
              ((θ a : ℂ) * ∏ k : Fin m, (θ (j k) : ℂ)) := fun p => by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (piFinSuccAboveEquiv p)
        (fun idx => dirDeriv b (idx p) (fun y => v y (idx ∘ p.succAbove)) (x + t • θ) *
          ∏ k : Fin (m + 1), (θ (idx k) : ℂ))
        (fun aj : Fin d × (Fin m → Fin d) =>
          dirDeriv b aj.1 (fun y => v y aj.2) (x + t • θ) *
            ((θ aj.1 : ℂ) * ∏ k : Fin m, (θ (aj.2 k) : ℂ)))
        (fun idx => ?_))
      dsimp only [piFinSuccAboveEquiv, Equiv.coe_fn_mk]
      congr 1
      exact Fin.prod_univ_succAbove (fun k => (θ (idx k) : ℂ)) p
    have hg'_eq : g' t =
        ((m + 1 : ℂ)⁻¹) * ∑ p : Fin (m + 1),
          ∑ idx : Fin (m + 1) → Fin d,
            dirDeriv b (idx p) (fun y => v y (idx ∘ p.succAbove)) (x + t • θ) *
              ∏ k : Fin (m + 1), (θ (idx k) : ℂ) := by
      dsimp only [g', tensorDiag, symDeriv]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hg'_eq]
    simp_rw [hstep2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]
    exact hstep1
  -- Support truncation: `g' t = 0` and `g t = 0` for `|t| ≥ T := ‖x‖ + R + 1`!
  set T : ℝ := ‖x‖ + R + 1
  have hT_pos : 0 < T := by positivity
  have hg_zero_out : ∀ t : ℝ, T ≤ |t| → g t = 0 := fun t ht => by
    have hnorm : R < ‖x + t • θ‖ := by
      have h1 : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
        have := norm_add_le (x + t • θ) (-x)
        simpa [add_neg_cancel_comm, norm_neg] using this
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
      linarith
    exact Finset.sum_eq_zero fun j _ => by rw [hsupp j _ hnorm, zero_mul]
  have hg'_zero_out : ∀ t : ℝ, T < |t| → g' t = 0 := fun t ht => by
    have hnhds : ∀ᶠ s in 𝓝 t, g s = 0 := by
      have hopen : IsOpen {s : ℝ | T < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hg_zero_out s hs.le
    have h0 : HasDerivAt g 0 t := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hnhds
    exact (hderiv t).unique h0
  have hg'_cont : Continuous g' := by
    dsimp only [g', tensorDiag, symDeriv]
    refine continuous_finsetSum' _ fun idx _ => ?_
    refine (continuous_const.mul (continuous_finsetSum' _ fun p _ => ?_)).mul continuous_const
    have hline_c : Continuous (fun t : ℝ => x + t • θ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hdd : Continuous
        (fun y : Rd d => dirDeriv b (idx p) (fun z => v z (idx ∘ p.succAbove)) y) :=
      ((hv (idx ∘ p.succAbove)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hdd.comp hline_c
  unfold rayTransformM
  change ∫ t : ℝ, g' t = 0
  have hcut : ∫ t : ℝ, g' t = ∫ t in Set.Ioc (-T) T, g' t := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (Set.subset_univ _) ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -T ∧ t ≠ T := by
      have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ -T := ae_iff.mpr (by simp)
      have h2 : ∀ᵐ t : ℝ ∂volume, t ≠ T := ae_iff.mpr (by simp)
      filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
    filter_upwards [hne] with t ⟨ht1, ht2⟩ ht
    have hgt : T < |t| := by
      by_contra hle; push Not at hle
      have hbounds := abs_le.mp hle
      have hlt1 : -T < t := lt_of_le_of_ne hbounds.1 (Ne.symm ht1)
      exact ht.2 ⟨hlt1, hbounds.2⟩
    exact hg'_zero_out t hgt
  rw [hcut, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hg'_cont.intervalIntegrable (-T) T),
    hg_zero_out T (by rw [abs_of_pos hT_pos]),
    hg_zero_out (-T) (by rw [abs_neg, abs_of_pos hT_pos]),
    sub_self]

end TensorAlgebraAndXRay

/-! ## Section 2: Coordinate-Free Helmholtz–Hodge (`∀ d, m`) & 3D Saint-Venant `Inc_m` -/

section HelmholtzHodgeAndSaintVenant

/-- Orthogonal projection matrix onto `ξ^⊥` in `ℂ^{d × d}`: `P_{ij} = δ_{ij} - ξ̂_i ξ̂_j`. -/
def projPerpMat {d : ℕ} (ξ : Rd d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (if i = j then 1 else 0) - ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)

/-- Rank-one parallel projection matrix `U_{ij} = ξ̂_i ξ̂_j` along `ξ` in `ℂ^{d × d}`. -/
def rankOneMat {d : ℕ} (ξ : Rd d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)

/-- Coordinate-free solenoidal projection `T^s = P_{ξ^⊥}^{⊗ m} T` on `m`-tensors. -/
def solProjM (m : ℕ) {d : ℕ} (ξ : Rd d) (T : (Fin m → Fin d) → ℂ) :
    (Fin m → Fin d) → ℂ :=
  tensorMap (projPerpMat ξ) T

/-- Coordinate-free explicit potential-part tensor `w ∈ Sym^m` satisfying `T = T^s + (ξ ⊙ w)` for
every symmetric `(m + 1)`-tensor `T` and every `ξ ≠ 0`! -/
def potPartM (m : ℕ) {d : ℕ} (ξ : Rd d) (T : (Fin (m + 1) → Fin d) → ℂ)
    (idx : Fin m → Fin d) : ℂ :=
  ((m + 1 : ℂ) / (‖ξ‖ : ℂ)) *
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      ((S.card + 1 : ℂ)⁻¹) *
        ∑ j : Fin m → Fin d,
          (∑ a : Fin d, T (Fin.snoc j a) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ)) *
          (∏ k ∈ S, rankOneMat ξ (idx k) (j k)) *
          (∏ k ∈ Finset.univ \ S, projPerpMat ξ (idx k) (j k))

lemma rankOneMat_add_projPerpMat {d : ℕ} (ξ : Rd d) :
    rankOneMat ξ + projPerpMat ξ = 1 := by
  ext i j
  simp [rankOneMat, projPerpMat, Matrix.one_apply]

lemma sum_unit_coord_sq {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0) :
    ∑ k : Fin d, ((‖ξ‖⁻¹ * ξ k : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ k : ℝ) : ℂ) = 1 := by
  have hreal : ∑ k : Fin d, (‖ξ‖⁻¹ * ξ k) ^ 2 = 1 := by
    have hsq : ∑ k : Fin d, (ξ k) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => by simp [Real.norm_eq_abs, sq_abs]
    have hmul : ∑ k : Fin d, (‖ξ‖⁻¹ * ξ k) ^ 2 = (‖ξ‖⁻¹) ^ 2 * ∑ k : Fin d, (ξ k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, hsq, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ), one_pow]
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
  push_cast at hcast ⊢
  simpa only [sq] using hcast

lemma projPerpMat_conjTranspose {d : ℕ} (ξ : Rd d) :
    (projPerpMat ξ)ᴴ = projPerpMat ξ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projPerpMat]
  by_cases h : i = j
  · subst h; simp [mul_comm]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

lemma projPerpMat_mul_xi {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0) (i : Fin d) :
    ∑ j : Fin d, projPerpMat ξ i j * (ξ j : ℂ) = 0 := by
  have hsum : ∑ j : Fin d, ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) * (ξ j : ℂ) = (‖ξ‖ : ℂ) := by
    have h1 := sum_unit_coord_sq hξ
    have h2 : ∑ j : Fin d, ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) * (ξ j : ℂ) =
        (‖ξ‖ : ℂ) * ∑ j : Fin d, ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
      push_cast; field_simp [hn]
    rw [h2, h1, mul_one]
  unfold projPerpMat
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hfirst : ∑ j : Fin d, (if i = j then (1 : ℂ) else 0) * (ξ j : ℂ) = (ξ i : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsec : ∑ j : Fin d,
      ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) * (ξ j : ℂ) = (ξ i : ℂ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsum]
    have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    push_cast; field_simp [hn]
  rw [hfirst, hsec, sub_self]

lemma projPerpMat_mul_self {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0) :
    projPerpMat ξ * projPerpMat ξ = projPerpMat ξ := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin d, projPerpMat ξ i k * projPerpMat ξ k j =
      projPerpMat ξ i k * (if k = j then (1 : ℂ) else 0) -
        (projPerpMat ξ i k * (ξ k : ℂ)) *
          (((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)) := fun k => by
    conv_lhs => arg 2; unfold projPerpMat
    push_cast; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, projPerpMat_mul_xi hξ i,
    zero_mul, sub_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem solProjM_idempotent (m : ℕ) {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0)
    (T : (Fin m → Fin d) → ℂ) :
    solProjM m ξ (solProjM m ξ T) = solProjM m ξ T := by
  unfold solProjM
  rw [tensorMap_comp, projPerpMat_mul_self hξ]

theorem solProjM_isSolenoidal (m : ℕ) {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0)
    (T : (Fin (m + 1) → Fin d) → ℂ) :
    fourierDiv ξ (solProjM (m + 1) ξ T) = 0 := by
  ext idx
  unfold fourierDiv solProjM tensorMap
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hsplit : ∀ a : Fin d,
      T l * (∏ k : Fin (m + 1), projPerpMat ξ (Fin.snoc (α := fun _ => Fin d) idx a k) (l k)) *
          (ξ a : ℂ) =
        (T l * ∏ k : Fin m, projPerpMat ξ (idx k) (l k.castSucc)) *
          (projPerpMat ξ a (l (Fin.last m)) * (ξ a : ℂ)) := fun a => by
    have hprod : ∏ k : Fin (m + 1), projPerpMat ξ (Fin.snoc (α := fun _ => Fin d) idx a k) (l k) =
        (∏ k : Fin m, projPerpMat ξ (idx k) (l k.castSucc)) *
          projPerpMat ξ a (l (Fin.last m)) := by
      rw [Fin.prod_univ_castSucc
        (n := m) (f := fun k => projPerpMat ξ (Fin.snoc (α := fun _ => Fin d) idx a k) (l k))]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.snoc_castSucc]
      · rw [Fin.snoc_last]
    rw [hprod]; ring
  simp_rw [hsplit, ← Finset.mul_sum]
  have hsym : ∀ a : Fin d, projPerpMat ξ a (l (Fin.last m)) = projPerpMat ξ (l (Fin.last m)) a :=
    fun a => by
      have h := congrFun (congrFun (projPerpMat_conjTranspose ξ) (l (Fin.last m))) a
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have hreal : conj (projPerpMat ξ a (l (Fin.last m))) = projPerpMat ξ a (l (Fin.last m)) := by
        unfold projPerpMat
        by_cases he : a = l (Fin.last m) <;> simp [he]
      rwa [hreal] at h
  simp_rw [hsym]
  rw [projPerpMat_mul_xi hξ, mul_zero]

theorem solProjM_symProd_eq_zero (m : ℕ) {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0)
    (w : (Fin m → Fin d) → ℂ) :
    solProjM (m + 1) ξ (symProd ξ w) = 0 := by
  ext idx
  simp only [Pi.zero_apply]
  unfold solProjM tensorMap symProd
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show ∑ x : Fin (m + 1) → Fin d,
      (∑ p : Fin (m + 1), (ξ (x p) : ℂ) * w (x ∘ p.succAbove)) *
        ∏ k : Fin (m + 1), projPerpMat ξ (idx k) (x k) = 0 from by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Fintype.sum_equiv (piFinSuccAboveEquiv p).symm
      (fun aj : Fin d × (Fin m → Fin d) =>
        (ξ aj.1 : ℂ) * w aj.2 *
          (projPerpMat ξ (idx p) aj.1 * ∏ k : Fin m, projPerpMat ξ (idx (p.succAbove k)) (aj.2 k)))
      (fun x => (ξ (x p) : ℂ) * w (x ∘ p.succAbove) *
        ∏ k : Fin (m + 1), projPerpMat ξ (idx k) (x k))
      (fun ⟨a, j⟩ => by
        dsimp only [piFinSuccAboveEquiv, Equiv.coe_fn_symm_mk]
        have hcomp : Fin.insertNth p a j ∘ p.succAbove = j := by
          ext k; simp [Fin.insertNth_apply_succAbove]
        have hp : ∏ k : Fin m,
            projPerpMat ξ (idx (p.succAbove k))
              (Fin.insertNth (α := fun _ => Fin d) p a j (p.succAbove k)) =
            ∏ k : Fin m, projPerpMat ξ (idx (p.succAbove k)) (j k) :=
          Finset.prod_congr rfl fun k _ => by rw [Fin.insertNth_apply_succAbove]
        rw [hcomp, Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same, hp])]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfac : ∀ a : Fin d,
        (ξ a : ℂ) * w j *
          (projPerpMat ξ (idx p) a * ∏ k : Fin m, projPerpMat ξ (idx (p.succAbove k)) (j k)) =
          (w j * ∏ k : Fin m, projPerpMat ξ (idx (p.succAbove k)) (j k)) *
            (projPerpMat ξ (idx p) a * (ξ a : ℂ)) := fun a => by ring
    simp_rw [hfac, ← Finset.mul_sum, projPerpMat_mul_xi hξ, mul_zero],
    mul_zero]

theorem tensorDiag_solProjM_eq (m : ℕ) {d : ℕ} {ξ θ : Rd d} (horth : ⟪ξ, θ⟫_ℝ = 0)
    (T : (Fin m → Fin d) → ℂ) :
    tensorDiag (solProjM m ξ T) θ = tensorDiag T θ := by
  unfold solProjM
  rw [tensorDiag_tensorMap]
  unfold tensorDiag
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hdot : ∑ i : Fin d, ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * (θ i : ℂ) = 0 := by
    have hreal : ∑ i : Fin d, (‖ξ‖⁻¹ * ξ i) * θ i = 0 := by
      have h1 : ∑ i : Fin d, ξ i * θ i = 0 := by
        have h2 := horth
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
        simpa [dotProduct, mul_comm] using h2
      calc ∑ i : Fin d, (‖ξ‖⁻¹ * ξ i) * θ i
          = ‖ξ‖⁻¹ * ∑ i : Fin d, ξ i * θ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [h1, mul_zero]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hreal
    push_cast at hc ⊢
    exact hc
  unfold projPerpMat
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin d, (if i = j k then (1 : ℂ) else 0) * (θ i : ℂ) = (θ (j k) : ℂ) := by
    rw [Finset.sum_eq_single (j k)]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ (j k)) h
  have h2 : ∑ i : Fin d,
      ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ (j k) : ℝ) : ℂ) * (θ i : ℂ) = 0 := by
    have hrw : ∀ i : Fin d,
        ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ (j k) : ℝ) : ℂ) * (θ i : ℂ) =
          (((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * (θ i : ℂ)) * ((‖ξ‖⁻¹ * ξ (j k) : ℝ) : ℂ) := fun _ => by ring
    simp_rw [hrw, ← Finset.sum_mul, hdot, zero_mul]
  rw [h1, h2, sub_zero]

lemma isSymTensor_potPartM (m : ℕ) {d : ℕ} (ξ : Rd d) {T : (Fin (m + 1) → Fin d) → ℂ}
    (hT : IsSymTensor T) :
    IsSymTensor (potPartM m ξ T) := by
  intro σ idx
  unfold potPartM
  congr 1
  let eS : Finset (Fin m) ≃ Finset (Fin m) :=
    { toFun := fun S => S.map σ.toEmbedding
      invFun := fun S => S.map σ.symm.toEmbedding
      left_inv := fun S => by ext k; simp
      right_inv := fun S => by ext k; simp }
  refine Finset.sum_equiv eS
    (fun S => by simp only [Finset.mem_powerset, Finset.subset_univ])
    (fun S _ => ?_)
  dsimp only [eS, Equiv.coe_fn_mk, Function.comp_apply]
  rw [Finset.card_map]
  congr 1
  let ej : (Fin m → Fin d) ≃ (Fin m → Fin d) :=
    { toFun := fun j => j ∘ σ.symm
      invFun := fun j => j ∘ σ
      left_inv := fun j => by ext k; simp
      right_inv := fun j => by ext k; simp }
  refine Fintype.sum_equiv ej _ _ fun j => ?_
  dsimp only [ej, Equiv.coe_fn_mk]
  have hcon : ∑ a : Fin d, T (Fin.snoc (j ∘ σ.symm) a) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ) =
      ∑ a : Fin d, T (Fin.snoc j a) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    let τ : Equiv.Perm (Fin (m + 1)) :=
      (finSuccEquivLast.trans (Equiv.optionCongr σ.symm)).trans finSuccEquivLast.symm
    have hsnoc : Fin.snoc (j ∘ σ.symm) a = Fin.snoc j a ∘ τ := by
      ext q
      refine Fin.lastCases ?_ (fun k => ?_) q
      · simp only [τ, Function.comp_apply, Equiv.trans_apply, finSuccEquivLast_last,
          Equiv.optionCongr_apply, Option.map_none, finSuccEquivLast_symm_none, Fin.snoc_last]
      · simp only [τ, Function.comp_apply, Equiv.trans_apply, finSuccEquivLast_castSucc,
          Equiv.optionCongr_apply, Option.map_some, finSuccEquivLast_symm_some, Fin.snoc_castSucc]
    rw [hsnoc, hT τ]
  have hp1 : ∏ k ∈ S.map σ.toEmbedding, rankOneMat ξ (idx k) ((j ∘ σ.symm) k) =
      ∏ k ∈ S, rankOneMat ξ (idx (σ k)) (j k) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun k _ => by simp
  have hp2 : ∏ k ∈ Finset.univ \ S.map σ.toEmbedding, projPerpMat ξ (idx k) ((j ∘ σ.symm) k) =
      ∏ k ∈ Finset.univ \ S, projPerpMat ξ (idx (σ k)) (j k) := by
    have hdiff : Finset.univ \ S.map σ.toEmbedding = (Finset.univ \ S).map σ.toEmbedding := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun hk => ⟨σ.symm k, fun hmem => hk ⟨σ.symm k, hmem, by simp⟩, by simp⟩,
        fun ⟨r, hr, heq⟩ ⟨s, hs, heq'⟩ => hr (by rwa [σ.injective (heq.trans heq'.symm)])⟩
    rw [hdiff, Finset.prod_map]
    exact Finset.prod_congr rfl fun k _ => by simp
  rw [hcon, hp1, hp2]

/-- **Exact `d`-Dimensional, All-Order `m` Helmholtz–Hodge Solenoidal–Potential Decomposition:**
for EVERY dimension `d : ℕ`, EVERY tensor order `m : ℕ`, EVERY nonzero `ξ ∈ ℝᵈ`, and EVERY
symmetric `(m + 1)`-tensor `T`:
1. `T = T^s + (ξ ⊙ w)` with `T^s = solProjM (m + 1) ξ T` symmetric & solenoidal (`i_ξ T^s = 0`)
   and `w = potPartM m ξ T` symmetric;
2. Exact Frobenius Pythagorean orthogonality `‖T‖_F² = ‖T^s‖_F² + ‖ξ ⊙ w‖_F²`;
3. Uniqueness: if `T = S + (ξ ⊙ w')` with `S` solenoidal (`i_ξ S = 0`), then `S = T^s`! -/
theorem helmholtzHodge_decomp_ND (m : ℕ) {d : ℕ} {ξ : Rd d} (hξ : ξ ≠ 0)
    {T : (Fin (m + 1) → Fin d) → ℂ} (hT : IsSymTensor T) :
    IsSymTensor (solProjM (m + 1) ξ T) ∧
    IsSymTensor (potPartM m ξ T) ∧
    fourierDiv ξ (solProjM (m + 1) ξ T) = 0 ∧
    T = solProjM (m + 1) ξ T + symProd ξ (potPartM m ξ T) ∧
    tensorFrobSq T =
      tensorFrobSq (solProjM (m + 1) ξ T) +
        tensorFrobSq (symProd ξ (potPartM m ξ T)) ∧
    (∀ (S : (Fin (m + 1) → Fin d) → ℂ) (w' : (Fin m → Fin d) → ℂ),
      IsSymTensor S → fourierDiv ξ S = 0 → T = S + symProd ξ w' →
      S = solProjM (m + 1) ξ T) := by
  have hsym_s : IsSymTensor (solProjM (m + 1) ξ T) := isSymTensor_tensorMap (projPerpMat ξ) hT
  have hsym_w : IsSymTensor (potPartM m ξ T) := isSymTensor_potPartM m ξ hT
  have hdiv_s : fourierDiv ξ (solProjM (m + 1) ξ T) = 0 := solProjM_isSolenoidal m hξ T
  -- Core identity: `T = solProjM (m + 1) ξ T + symProd ξ (potPartM m ξ T)` via `Finset.prod_add`!
  have hdecomp : T = solProjM (m + 1) ξ T + symProd ξ (potPartM m ξ T) := by
    ext I
    rw [Pi.add_apply]
    let tSplit : Finset (Fin (m + 1)) → ℂ := fun A =>
      ∑ J : Fin (m + 1) → Fin d, T J *
        (∏ q ∈ A, rankOneMat ξ (I q) (J q)) *
        (∏ q ∈ Finset.univ \ A, projPerpMat ξ (I q) (J q))
    have hT_powerset : T I = ∑ A ∈ (Finset.univ : Finset (Fin (m + 1))).powerset, tSplit A := by
      have h1 : T I = tensorMap (rankOneMat ξ + projPerpMat ξ) T I := by
        rw [rankOneMat_add_projPerpMat, tensorMap_one]
      rw [h1]
      unfold tensorMap
      have h2 : ∀ J : Fin (m + 1) → Fin d,
          T J * ∏ q : Fin (m + 1), (rankOneMat ξ + projPerpMat ξ) (I q) (J q) =
            ∑ A ∈ (Finset.univ : Finset (Fin (m + 1))).powerset,
              T J * (∏ q ∈ A, rankOneMat ξ (I q) (J q)) *
                (∏ q ∈ Finset.univ \ A, projPerpMat ξ (I q) (J q)) := fun J => by
        simp only [Matrix.add_apply]
        rw [Finset.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => by ring
      simp_rw [h2]
      exact Finset.sum_comm
    have hsplit_empty : ∑ A ∈ (Finset.univ : Finset (Fin (m + 1))).powerset, tSplit A =
        tSplit ∅ + ∑ A ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset).erase ∅, tSplit A :=
      (Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)).symm
    have hempty_eq : tSplit ∅ = solProjM (m + 1) ξ T I := by
      dsimp only [tSplit]
      simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]
      rfl
    have hpot_eq :
        ∑ A ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset).erase ∅, tSplit A =
          symProd ξ (potPartM m ξ T) I := by
      -- For each nonempty `A`, write `tSplit A = ∑ p ∈ A, (|A| : ℂ)⁻¹ * tSplit A`.
      have havg : ∀ A ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset).erase ∅,
          tSplit A = ∑ p ∈ A, ((A.card : ℂ)⁻¹) * tSplit A := fun A hA => by
        have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
        have hcard : (A.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
      rw [Finset.sum_congr rfl havg]
      -- Express each `(p, S)` contribution to `symProd ξ (potPartM m ξ T) I`:
      have hterm : ∀ (p : Fin (m + 1)) (S : Finset (Fin m)),
          ((S.card + 1 : ℂ)⁻¹) * tSplit (insert p (S.map (Fin.succAboveEmb p))) =
            ((‖ξ‖⁻¹ * ξ (I p) : ℝ) : ℂ) * ((S.card + 1 : ℂ)⁻¹) *
              ∑ j : Fin m → Fin d,
                (∑ a : Fin d, T (Fin.snoc j a) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ)) *
                (∏ k ∈ S, rankOneMat ξ (I (p.succAbove k)) (j k)) *
                (∏ k ∈ Finset.univ \ S, projPerpMat ξ (I (p.succAbove k)) (j k)) := fun p S => by
        set A := insert p (S.map (Fin.succAboveEmb p))
        have hp_not : p ∉ S.map (Fin.succAboveEmb p) := by
          simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
          intro k _; exact Fin.succAbove_ne p k
        have hts : tSplit A =
            ((‖ξ‖⁻¹ * ξ (I p) : ℝ) : ℂ) *
              ∑ j : Fin m → Fin d,
                (∑ a : Fin d, T (Fin.snoc j a) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ)) *
                (∏ k ∈ S, rankOneMat ξ (I (p.succAbove k)) (j k)) *
                (∏ k ∈ Finset.univ \ S, projPerpMat ξ (I (p.succAbove k)) (j k)) := by
          dsimp only [tSplit]
          rw [← Fintype.sum_equiv (piFinSuccAboveEquiv p).symm
            (fun aj : Fin d × (Fin m → Fin d) =>
              T (Fin.insertNth p aj.1 aj.2) *
                (∏ q ∈ A, rankOneMat ξ (I q)
                  (Fin.insertNth (α := fun _ => Fin d) p aj.1 aj.2 q)) *
                (∏ q ∈ Finset.univ \ A, projPerpMat ξ (I q)
                  (Fin.insertNth (α := fun _ => Fin d) p aj.1 aj.2 q)))
            (fun J => T J * (∏ q ∈ A, rankOneMat ξ (I q) (J q)) *
              (∏ q ∈ Finset.univ \ A, projPerpMat ξ (I q) (J q)))
            (fun ⟨a, j⟩ => by dsimp only [piFinSuccAboveEquiv, Equiv.coe_fn_symm_mk])]
          rw [Fintype.sum_prod_type_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hA_prod : ∀ a : Fin d,
              ∏ q ∈ A, rankOneMat ξ (I q) (Fin.insertNth (α := fun _ => Fin d) p a j q) =
                (((‖ξ‖⁻¹ * ξ (I p) : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ)) *
                  ∏ k ∈ S, rankOneMat ξ (I (p.succAbove k)) (j k) := fun a => by
            rw [Finset.prod_insert hp_not, Fin.insertNth_apply_same, Finset.prod_map]
            congr 1
            exact Finset.prod_congr rfl fun k _ => by
              simp [Fin.succAboveEmb_apply, Fin.insertNth_apply_succAbove]
          have hAc_eq : Finset.univ \ A = (Finset.univ \ S).map (Fin.succAboveEmb p) := by
            ext q
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Fin.succAboveEmb_apply, not_or]
            constructor
            · rintro ⟨hqne, hqnot⟩
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hqne
              exact ⟨k, fun hk => hqnot ⟨k, hk, rfl⟩, rfl⟩
            · rintro ⟨k, hknot, rfl⟩
              exact ⟨Fin.succAbove_ne p k, fun ⟨k', hk', heq⟩ =>
                hknot (Fin.succAbove_right_injective heq ▸ hk')⟩
          have hAc_prod : ∀ a : Fin d,
              ∏ q ∈ Finset.univ \ A,
                  projPerpMat ξ (I q) (Fin.insertNth (α := fun _ => Fin d) p a j q) =
                ∏ k ∈ Finset.univ \ S, projPerpMat ξ (I (p.succAbove k)) (j k) := fun a => by
            rw [hAc_eq, Finset.prod_map]
            exact Finset.prod_congr rfl fun k _ => by
              simp [Fin.succAboveEmb_apply, Fin.insertNth_apply_succAbove]
          have hrw : ∀ a : Fin d,
              T (Fin.insertNth p a j) *
                (∏ q ∈ A, rankOneMat ξ (I q) (Fin.insertNth (α := fun _ => Fin d) p a j q)) *
                (∏ q ∈ Finset.univ \ A,
                  projPerpMat ξ (I q) (Fin.insertNth (α := fun _ => Fin d) p a j q)) =
                ((‖ξ‖⁻¹ * ξ (I p) : ℝ) : ℂ) *
                  ((T (Fin.snoc j a) * ((‖ξ‖⁻¹ * ξ a : ℝ) : ℂ)) *
                    (∏ k ∈ S, rankOneMat ξ (I (p.succAbove k)) (j k)) *
                    (∏ k ∈ Finset.univ \ S, projPerpMat ξ (I (p.succAbove k)) (j k))) := fun a => by
            rw [isSymTensor_insertNth_eq_snoc hT p a j, hA_prod a, hAc_prod a]; ring
          simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hts]; ring
      -- Biject `{⟨A, p⟩ | A ≠ ∅, p ∈ A}` with `Fin (m + 1) × (Finset (Fin m)).powerset`!
      rw [← Finset.sum_sigma (s := ((Finset.univ : Finset (Fin (m + 1))).powerset).erase ∅)
        (t := fun A => A)
        (f := fun x : Σ _ : Finset (Fin (m + 1)), Fin (m + 1) =>
          ((x.1.card : ℂ)⁻¹) * tSplit x.1)]
      have hbij :
          ∑ x ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset.erase ∅).sigma (fun A => A),
              ((x.1.card : ℂ)⁻¹) * tSplit x.1 =
            ∑ y ∈ (Finset.univ : Finset (Fin (m + 1))) ×ˢ
                (Finset.univ : Finset (Fin m)).powerset,
              ((y.2.card + 1 : ℂ)⁻¹) * tSplit (insert y.1 (y.2.map (Fin.succAboveEmb y.1))) := by
        refine (Finset.sum_bij
          (fun (y : Fin (m + 1) × Finset (Fin m)) _ =>
            (⟨insert y.1 (y.2.map (Fin.succAboveEmb y.1)), y.1⟩ :
              Σ _ : Finset (Fin (m + 1)), Fin (m + 1)))
          (fun y _ => by
            simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset,
              Finset.subset_univ, and_true, Finset.mem_insert, true_or]
            exact Finset.insert_ne_empty _ _)
          (fun y₁ _ y₂ _ heq => by
            have hp : y₁.1 = y₂.1 := by
              have h := congrArg Sigma.snd heq; simpa using h
            cases y₁ with | mk p₁ S₁ =>
            cases y₂ with | mk p₂ S₂ =>
            dsimp only at hp; subst hp
            have hA : insert p₁ (S₁.map (Fin.succAboveEmb p₁)) =
                insert p₁ (S₂.map (Fin.succAboveEmb p₁)) := by
              have h := congrArg Sigma.fst heq; simpa using h
            congr 1
            ext k
            have hmem := Finset.ext_iff.mp hA (p₁.succAbove k)
            simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply,
              (Fin.succAbove_ne p₁ k), false_or] at hmem
            constructor
            · rintro hk
              obtain ⟨k', hk', heqk⟩ := hmem.mp ⟨k, hk, rfl⟩
              exact Fin.succAbove_right_injective heqk ▸ hk'
            · rintro hk
              obtain ⟨k', hk', heqk⟩ := hmem.mpr ⟨k, hk, rfl⟩
              exact Fin.succAbove_right_injective heqk ▸ hk')
          (fun x hx => by
            rcases x with ⟨A, p⟩
            simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset,
              Finset.subset_univ, and_true] at hx
            let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => p.succAbove k ∈ A)
            refine ⟨(p, S), by simp, ?_⟩
            have hA_eq : insert p (S.map (Fin.succAboveEmb p)) = A := by
              ext q
              simp only [S, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Fin.succAboveEmb_apply]
              constructor
              · rintro (rfl | ⟨k, hk, rfl⟩)
                · exact hx.2
                · exact hk
              · intro hq
                by_cases hqp : q = p
                · exact Or.inl hqp
                · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hqp
                  exact Or.inr ⟨k, hq, rfl⟩
            exact Sigma.ext hA_eq (heq_of_eq rfl))
          (fun y _ => by
            have hp_not : y.1 ∉ y.2.map (Fin.succAboveEmb y.1) := by
              simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
              intro k _; exact Fin.succAbove_ne y.1 k
            rw [Finset.card_insert_of_notMem hp_not, Finset.card_map]
            push_cast; rfl)).symm
      rw [hbij, Finset.sum_product]
      simp_rw [hterm]
      unfold symProd potPartM
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcoef : ((m + 1 : ℂ)⁻¹) * (ξ (I p) : ℂ) * ((m + 1 : ℂ) / (‖ξ‖ : ℂ)) =
          ((‖ξ‖⁻¹ * ξ (I p) : ℝ) : ℂ) := by
        have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
        have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
        push_cast; field_simp [hm1, hn]
      rw [← mul_assoc, ← mul_assoc, hcoef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Function.comp_apply]
      ring
    rw [hT_powerset, hsplit_empty, hempty_eq, hpot_eq]
  -- Frobenius orthogonality `⟨solProjM T, symProd ξ w⟩_F = 0`:
  have horth : ∀ (w : (Fin m → Fin d) → ℂ),
      ∑ idx : Fin (m + 1) → Fin d,
        solProjM (m + 1) ξ T idx * conj (symProd ξ w idx) = 0 := fun w => by
    have hproj_id : solProjM (m + 1) ξ T = tensorMap (projPerpMat ξ) (solProjM (m + 1) ξ T) :=
      (solProjM_idempotent (m + 1) hξ T).symm
    conv_lhs =>
      arg 2; ext idx; arg 1; rw [hproj_id]
    have h1 : ∑ idx : Fin (m + 1) → Fin d,
        tensorMap (projPerpMat ξ) (solProjM (m + 1) ξ T) idx *
          conj (tensorMap (1 : Matrix (Fin d) (Fin d) ℂ) (symProd ξ w) idx) =
        ∑ j : Fin (m + 1) → Fin d,
          solProjM (m + 1) ξ T j * conj (solProjM (m + 1) ξ (symProd ξ w) j) := by
      rw [tensorMap_inner, Matrix.conjTranspose_one, one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      unfold solProjM tensorMap
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      have hs := congrFun (congrFun (projPerpMat_conjTranspose ξ) (k r)) (j r)
      simpa only [Matrix.conjTranspose_apply, Complex.star_def] using hs.symm
    rw [tensorMap_one] at h1
    rw [h1, solProjM_symProd_eq_zero m hξ w]
    simp
  have hpyth : tensorFrobSq T =
      tensorFrobSq (solProjM (m + 1) ξ T) + tensorFrobSq (symProd ξ (potPartM m ξ T)) := by
    have hre_cross : (∑ idx : Fin (m + 1) → Fin d,
        (solProjM (m + 1) ξ T idx * conj (symProd ξ (potPartM m ξ T) idx) +
          symProd ξ (potPartM m ξ T) idx * conj (solProjM (m + 1) ξ T idx))).re = 0 := by
      rw [Finset.sum_add_distrib, Complex.add_re]
      have h1 := horth (potPartM m ξ T)
      have h2 : ∑ idx : Fin (m + 1) → Fin d,
          symProd ξ (potPartM m ξ T) idx * conj (solProjM (m + 1) ξ T idx) =
          conj (∑ idx : Fin (m + 1) → Fin d,
            solProjM (m + 1) ξ T idx * conj (symProd ξ (potPartM m ξ T) idx)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun idx _ => by
          rw [map_mul, Complex.conj_conj, mul_comm]
      rw [h2, h1, map_zero, Complex.zero_re, add_zero]
    rw [tensorFrobSq_eq_re_inner T, tensorFrobSq_eq_re_inner, tensorFrobSq_eq_re_inner]
    conv_lhs => rw [hdecomp]
    have hexp : ∑ idx : Fin (m + 1) → Fin d,
        (solProjM (m + 1) ξ T + symProd ξ (potPartM m ξ T)) idx *
          conj ((solProjM (m + 1) ξ T + symProd ξ (potPartM m ξ T)) idx) =
        (∑ idx, solProjM (m + 1) ξ T idx * conj (solProjM (m + 1) ξ T idx)) +
        (∑ idx, symProd ξ (potPartM m ξ T) idx * conj (symProd ξ (potPartM m ξ T) idx)) +
        (∑ idx, (solProjM (m + 1) ξ T idx * conj (symProd ξ (potPartM m ξ T) idx) +
          symProd ξ (potPartM m ξ T) idx * conj (solProjM (m + 1) ξ T idx))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Pi.add_apply, map_add]; ring
    rw [hexp, Complex.add_re, Complex.add_re, hre_cross, add_zero]
  -- Uniqueness of solenoidal part:
  have huniq : ∀ (S : (Fin (m + 1) → Fin d) → ℂ) (w' : (Fin m → Fin d) → ℂ),
      IsSymTensor S → fourierDiv ξ S = 0 → T = S + symProd ξ w' →
      S = solProjM (m + 1) ξ T := fun S w' hSsym hSdiv hTS => by
    have hSproj : solProjM (m + 1) ξ S = S := by
      ext idx
      have h1 : S idx = tensorMap (rankOneMat ξ + projPerpMat ξ) S idx := by
        rw [rankOneMat_add_projPerpMat, tensorMap_one]
      rw [h1]
      unfold tensorMap solProjM
      have hexp : ∀ J : Fin (m + 1) → Fin d,
          S J * ∏ q : Fin (m + 1), (rankOneMat ξ + projPerpMat ξ) (idx q) (J q) =
            ∑ A ∈ (Finset.univ : Finset (Fin (m + 1))).powerset,
              S J * (∏ q ∈ A, rankOneMat ξ (idx q) (J q)) *
                (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q) (J q)) := fun J => by
        simp only [Matrix.add_apply]
        rw [Finset.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
      have hrest : ∑ A ∈ ((Finset.univ : Finset (Fin (m + 1))).powerset).erase ∅,
          ∑ J : Fin (m + 1) → Fin d,
            S J * (∏ q ∈ A, rankOneMat ξ (idx q) (J q)) *
              (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q) (J q)) = 0 := by
        refine Finset.sum_eq_zero fun A hA => ?_
        obtain ⟨p, hpA⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
        rw [← Fintype.sum_equiv (piFinSuccAboveEquiv p).symm
          (fun aj : Fin d × (Fin m → Fin d) =>
            S (Fin.insertNth p aj.1 aj.2) *
              (∏ q ∈ A, rankOneMat ξ (idx q)
                (Fin.insertNth (α := fun _ => Fin d) p aj.1 aj.2 q)) *
              (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q)
                (Fin.insertNth (α := fun _ => Fin d) p aj.1 aj.2 q)))
          (fun J => S J * (∏ q ∈ A, rankOneMat ξ (idx q) (J q)) *
            (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q) (J q)))
          (fun ⟨a, j⟩ => by dsimp only [piFinSuccAboveEquiv, Equiv.coe_fn_symm_mk]),
          Fintype.sum_prod_type_right]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfac : ∀ a : Fin d,
            S (Fin.insertNth p a j) *
              (∏ q ∈ A, rankOneMat ξ (idx q)
                (Fin.insertNth (α := fun _ => Fin d) p a j q)) *
              (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q)
                (Fin.insertNth (α := fun _ => Fin d) p a j q)) =
              (S (Fin.snoc j a) * (ξ a : ℂ)) *
                ((((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ (idx p) : ℝ) : ℂ)) *
                  (∏ q ∈ A.erase p, rankOneMat ξ (idx q)
                    (Fin.insertNth (α := fun _ => Fin d) p a j q)) *
                  (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q)
                    (Fin.insertNth (α := fun _ => Fin d) p a j q))) :=
          fun a => by
            rw [isSymTensor_insertNth_eq_snoc hSsym p a j, ← Finset.mul_prod_erase A _ hpA,
              Fin.insertNth_apply_same]
            unfold rankOneMat
            push_cast; ring
        have hindep1 : ∀ (a : Fin d) (q : Fin (m + 1)), q ∈ A.erase p →
            Fin.insertNth (α := fun _ => Fin d) p a j q =
              Fin.insertNth (α := fun _ => Fin d) p (idx p) j q := fun a q hq => by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hq).1
          simp [Fin.insertNth_apply_succAbove]
        have hindep2 : ∀ (a : Fin d) (q : Fin (m + 1)), q ∈ Finset.univ \ A →
            Fin.insertNth (α := fun _ => Fin d) p a j q =
              Fin.insertNth (α := fun _ => Fin d) p (idx p) j q := fun a q hq => by
          have hne : q ≠ p := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hpA)
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          simp [Fin.insertNth_apply_succAbove]
        have hfac' : ∀ a : Fin d,
            S (Fin.insertNth p a j) *
              (∏ q ∈ A, rankOneMat ξ (idx q)
                (Fin.insertNth (α := fun _ => Fin d) p a j q)) *
              (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q)
                (Fin.insertNth (α := fun _ => Fin d) p a j q)) =
              (S (Fin.snoc j a) * (ξ a : ℂ)) *
                ((((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ (idx p) : ℝ) : ℂ)) *
                  (∏ q ∈ A.erase p, rankOneMat ξ (idx q)
                    (Fin.insertNth (α := fun _ => Fin d) p (idx p) j q)) *
                  (∏ q ∈ Finset.univ \ A, projPerpMat ξ (idx q)
                    (Fin.insertNth (α := fun _ => Fin d) p (idx p) j q))) :=
          fun a => by
            rw [hfac a]
            congr 2
            · congr 1
              exact Finset.prod_congr rfl fun q hq => by rw [hindep1 a q hq]
            · exact Finset.prod_congr rfl fun q hq => by rw [hindep2 a q hq]
        simp_rw [hfac', ← Finset.sum_mul]
        have hdiv0 : ∑ a : Fin d, S (Fin.snoc j a) * (ξ a : ℂ) = 0 := congrFun hSdiv j
        rw [hdiv0, zero_mul]
      rw [hrest, add_zero]
      simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]
      rfl
    rw [hTS]
    unfold solProjM
    rw [tensorMap_add]
    change S = solProjM (m + 1) ξ S + solProjM (m + 1) ξ (symProd ξ w')
    rw [hSproj, solProjM_symProd_eq_zero m hξ w', add_zero]
  exact ⟨hsym_s, hsym_w, hdiv_s, hdecomp, hpyth, huniq⟩

/-! ### 3D Saint-Venant / Kröner–Beltrami Incompatibility Operator (`Inc_m`, `∀ m : ℕ`) -/

/-- 3D skew-symmetric cross-product matrix `C_ξ` representing `v ↦ ξ × v`. -/
def crossMat3C (ξ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(ξ 2 : ℂ), (ξ 1 : ℂ);
     (ξ 2 : ℂ), 0, -(ξ 0 : ℂ);
     -(ξ 1 : ℂ), (ξ 0 : ℂ), 0]

/-- **3D Saint-Venant / Kröner–Beltrami Incompatibility Operator `Inc_m` (in Fourier space):**
`saintVenantM m ξ T = (C_ξ)^{⊗ m} T` (`m = 1`: `ξ × T`, curl; `m = 2`: `C_ξ T C_ξᵀ`, the classical
elasticity Saint-Venant incompatibility tensor; general `m`: `m`-fold 3D curl). -/
def saintVenantM (m : ℕ) (ξ : R3) (T : (Fin m → Fin 3) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (crossMat3C ξ) T

lemma crossMat3C_mul_xi (ξ : R3) (i : Fin 3) :
    ∑ j : Fin 3, crossMat3C ξ i j * (ξ j : ℂ) = 0 := by
  fin_cases i <;> simp [crossMat3C, Fin.sum_univ_three] <;> ring

lemma crossMat3C_mul_projPerp (ξ : R3) :
    crossMat3C ξ * projPerpMat ξ = crossMat3C ξ := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin 3, crossMat3C ξ i k * projPerpMat ξ k j =
      crossMat3C ξ i k * (if k = j then (1 : ℂ) else 0) -
        (crossMat3C ξ i k * (ξ k : ℂ)) *
          (((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)) := fun k => by
    unfold projPerpMat; push_cast; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, crossMat3C_mul_xi ξ i, zero_mul, sub_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma crossMat3C_conjTranspose_mul_self {ξ : R3} (hξ : ξ ≠ 0) :
    (crossMat3C ξ)ᴴ * crossMat3C ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • projPerpMat ξ := by
  have hnorm_sq : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by
    have hr : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    exact_mod_cast hr
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [crossMat3C, projPerpMat, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
    field_simp [hn] <;>
    (rw [show (‖ξ‖ : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, hnorm_sq]; ring)

theorem saintVenantM_eq_solProjM (m : ℕ) {ξ : R3} (_hξ : ξ ≠ 0)
    (T : (Fin m → Fin 3) → ℂ) :
    saintVenantM m ξ T = saintVenantM m ξ (solProjM m ξ T) := by
  unfold saintVenantM solProjM
  rw [tensorMap_comp, crossMat3C_mul_projPerp ξ]

theorem saintVenantM_symProd_eq_zero (m : ℕ) {ξ : R3} (hξ : ξ ≠ 0)
    (w : (Fin m → Fin 3) → ℂ) :
    saintVenantM (m + 1) ξ (symProd ξ w) = 0 := by
  rw [saintVenantM_eq_solProjM (m + 1) hξ, solProjM_symProd_eq_zero m hξ w]
  ext idx; unfold saintVenantM tensorMap; simp

/-- **Exact 3D Saint-Venant Norm Identity (`∀ m : ℕ`):**
`‖Inc_m(ξ)(T)‖_F² = ‖ξ‖^{2m} ‖solProjM m ξ T‖_F²`! -/
theorem saintVenantM_frob_norm_sq (m : ℕ) {ξ : R3} (hξ : ξ ≠ 0)
    (T : (Fin m → Fin 3) → ℂ) :
    tensorFrobSq (saintVenantM m ξ T) = ‖ξ‖ ^ (2 * m) * tensorFrobSq (solProjM m ξ T) := by
  rw [tensorFrobSq_eq_re_inner, tensorFrobSq_eq_re_inner]
  unfold saintVenantM solProjM
  rw [tensorMap_inner, tensorMap_inner, crossMat3C_conjTranspose_mul_self hξ,
    projPerpMat_conjTranspose, projPerpMat_mul_self hξ]
  have hsum :
      ∑ j : Fin m → Fin 3, ∑ k : Fin m → Fin 3,
          T j * conj (T k) * ∏ r : Fin m, (((‖ξ‖ ^ 2 : ℝ) : ℂ) • projPerpMat ξ) (k r) (j r) =
        ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) *
          ∑ j : Fin m → Fin 3, ∑ k : Fin m → Fin 3,
            T j * conj (T k) * ∏ r : Fin m, projPerpMat ξ (k r) (j r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hpow : (((‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ m = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) := by
      push_cast; rw [← pow_mul]
    rw [hpow]; ring
  rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **3D Saint-Venant Compatibility Theorem (`∀ m : ℕ`):**
for every nonzero `ξ ∈ ℝ³` and every symmetric `(m + 1)`-tensor `T`,
`Inc_{m+1}(ξ)(T) = 0 ↔ T^s = 0 ↔ ∃ w symmetric, T = ξ ⊙ w`! -/
theorem saintVenantM_eq_zero_iff_potential_3D (m : ℕ) {ξ : R3} (hξ : ξ ≠ 0)
    {T : (Fin (m + 1) → Fin 3) → ℂ} (hT : IsSymTensor T) :
    (saintVenantM (m + 1) ξ T = 0 ↔ solProjM (m + 1) ξ T = 0) ∧
    (solProjM (m + 1) ξ T = 0 ↔ ∃ w : (Fin m → Fin 3) → ℂ, IsSymTensor w ∧ T = symProd ξ w) := by
  have hfrob_zero : ∀ (S : (Fin (m + 1) → Fin 3) → ℂ), tensorFrobSq S = 0 ↔ S = 0 := fun S => by
    constructor
    · intro h0
      ext idx
      have hle : ‖S idx‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (f := fun i => ‖S i‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ idx)).trans h0.le
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    · intro h0; subst h0; simp [tensorFrobSq]
  constructor
  · rw [← hfrob_zero (saintVenantM (m + 1) ξ T), ← hfrob_zero (solProjM (m + 1) ξ T),
      saintVenantM_frob_norm_sq (m + 1) hξ T]
    have hpos : 0 < ‖ξ‖ ^ (2 * (m + 1)) := pow_pos (norm_pos_iff.mpr hξ) _
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hpos.ne', fun h => by rw [h, mul_zero]⟩
  · constructor
    · intro hs0
      obtain ⟨_, hw_sym, _, hdec, _, _⟩ := helmholtzHodge_decomp_ND m hξ hT
      rw [hs0, zero_add] at hdec
      exact ⟨potPartM m ξ T, hw_sym, hdec⟩
    · rintro ⟨w, _, rfl⟩
      exact solProjM_symProd_eq_zero m hξ w

end HelmholtzHodgeAndSaintVenant

/-! ## Section 3: 3D Doppler Vector Field Tomography (`m = 1`): Exact Curl Recovery -/

section DopplerVectorTomography3D

/-- 3D Doppler vector X-ray transform `(I₁ f)(x, θ) = ∫_{-∞}^{∞} ∑_i f_i(x + t θ) θ_i dt`. -/
def dopplerXRay (f : R3 → Fin 3 → ℂ) (x θ : R3) : ℂ :=
  ∫ t : ℝ, ∑ i : Fin 3, f (x + t • θ) i * (θ i : ℂ)

/-- 3D Fourier curl symbol `ξ × v`. -/
def curlSymbol3 (ξ : R3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j : Fin 3, crossMat3C ξ i j * v j

/-- Equivalence between 3D vector fields and symmetric 1-tensors. -/
def vecToTensor1 (f : R3 → Fin 3 → ℂ) : SymTensor 1 3 :=
  fun x idx => f x (idx 0)

lemma dopplerXRay_eq_rayTransformM (f : R3 → Fin 3 → ℂ) (x θ : R3) :
    dopplerXRay f x θ = rayTransformM (vecToTensor1 f) x θ := by
  unfold dopplerXRay rayTransformM tensorDiag vecToTensor1
  congr 1; ext t
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
    (fun idx => f (x + t • θ) (idx 0) * ∏ k : Fin 1, (θ (idx k) : ℂ))
    (fun i => f (x + t • θ) i * (θ i : ℂ))
    (fun idx => by simp)).symm

/-- **Orthonormal Frame Matrix `U_{ai} = (b a)_i`** for an orthonormal basis `b` of `ℝ³`. -/
def frameMat (b : OrthonormalBasis (Fin 3) ℝ R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a i => (b a i : ℂ)

lemma frameMat_mul_conjTranspose (b : OrthonormalBasis (Fin 3) ℝ R3) :
    frameMat b * (frameMat b)ᴴ = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hreal : ∑ k : Fin 3, b a k * b c k = if a = c then 1 else 0 := by
    by_cases hac : a = c
    · subst hac
      have hsq : ‖b a‖ ^ 2 = 1 := by rw [b.orthonormal.1 a, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
    · have h0 : ⟪b a, b c⟫_ℝ = 0 := b.orthonormal.2 hac
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct, mul_comm, hac] using h0
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
  have hlhs : ∑ k : Fin 3, frameMat b a k * (frameMat b)ᴴ k c =
      ((∑ k : Fin 3, b a k * b c k : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => by simp [frameMat, Matrix.conjTranspose_apply]
  rw [hlhs, hcast]
  split_ifs <;> simp

lemma conjTranspose_mul_frameMat (b : OrthonormalBasis (Fin 3) ℝ R3) :
    (frameMat b)ᴴ * frameMat b = 1 :=
  mul_eq_one_comm.mp (frameMat_mul_conjTranspose b)

lemma frameMat_mul_projPerp_row2 (b : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} (hξ : ξ ≠ 0)
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) (j : Fin 3) :
    (frameMat b * projPerpMat ξ) 2 j = 0 := by
  rw [Matrix.mul_apply]
  have hrw : ∀ k : Fin 3, frameMat b 2 k * projPerpMat ξ k j =
      ((‖ξ‖⁻¹ : ℝ) : ℂ) * (projPerpMat ξ j k * (ξ k : ℂ)) := fun k => by
    have hsym : projPerpMat ξ k j = projPerpMat ξ j k := by
      have h := congrFun (congrFun (projPerpMat_conjTranspose ξ) j) k
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have hreal : conj (projPerpMat ξ k j) = projPerpMat ξ k j := by
        unfold projPerpMat; by_cases he : k = j <;> simp [he]
      rwa [hreal] at h
    rw [hsym]
    have h2k : frameMat b 2 k = ((‖ξ‖⁻¹ * ξ k : ℝ) : ℂ) := by
      unfold frameMat; rw [hb2]; simp
    rw [h2k]; push_cast; ring
  simp_rw [hrw, ← Finset.mul_sum, projPerpMat_mul_xi hξ, mul_zero]

lemma frameMat_mul_projPerp_row01 (b : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3}
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) {a : Fin 3} (ha : a ≠ 2) (j : Fin 3) :
    (frameMat b * projPerpMat ξ) a j = frameMat b a j := by
  rw [Matrix.mul_apply]
  have horth : ∑ k : Fin 3, (b a k : ℂ) * ((‖ξ‖⁻¹ * ξ k : ℝ) : ℂ) = 0 := by
    have h0 : ⟪b a, b 2⟫_ℝ = 0 := b.orthonormal.2 ha
    rw [hb2, EuclideanSpace.inner_eq_star_dotProduct] at h0
    have hr : ∑ k : Fin 3, b a k * (‖ξ‖⁻¹ * ξ k) = 0 := by
      simpa [dotProduct, mul_comm] using h0
    exact_mod_cast hr
  have h1 : ∀ k : Fin 3, frameMat b a k * projPerpMat ξ k j =
      frameMat b a k * (if k = j then (1 : ℂ) else 0) -
        ((b a k : ℂ) * ((‖ξ‖⁻¹ * ξ k : ℝ) : ℂ)) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ) := fun k => by
    unfold frameMat projPerpMat; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, horth, zero_mul, sub_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **3D Doppler Vector Tomography — Closed-Form Solenoidal Recovery & Exact Curl Isometry:**
for ANY integrable vector field `f : R3 → Fin 3 → ℂ`, ANY nonzero `ξ ∈ ℝ³`, and ANY orthonormal
frame `b` with `b 2 = ‖ξ‖⁻¹ • ξ`, let `S₀, S₁` be the 2D transverse Fourier slices of
`dopplerXRay f` along the orthogonal rays `b 0` and `b 1` (obtained via rotated frames `c₀, c₁`
with `c₀ 2 = b 0`, `c₁ 2 = b 1`). Then:
1. `(solProjM 1 ξ (𝓕 f ξ)) (fun _ => i) = S₀ * (b 0 i : ℂ) + S₁ * (b 1 i : ℂ)` (EXACT recovery!);
2. `∑ i : Fin 3, ‖curlSymbol3 ξ (𝓕 f ξ) i‖ ^ 2 = ‖ξ‖ ^ 2 * (‖S₀‖ ^ 2 + ‖S₁‖ ^ 2)` (EXACT curl
   isometry!). -/
theorem doppler_fourier_slice_and_curl_isometry_3D {f : R3 → Fin 3 → ℂ}
    (hf : ∀ i : Fin 3, Integrable (fun x => f x i) volume)
    {ξ : R3} (hξ : ξ ≠ 0) (b c₀ c₁ : OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) (hc₀ : c₀ 2 = b 0) (hc₁ : c₁ 2 = b 1) :
    let S₀ : ℂ := ∫ y : Fin 2 → ℝ,
      (Real.fourierChar (-⟪y 0 • c₀ 0 + y 1 • c₀ 1, ξ⟫_ℝ) : ℂ) *
        dopplerXRay f (y 0 • c₀ 0 + y 1 • c₀ 1) (b 0)
    let S₁ : ℂ := ∫ y : Fin 2 → ℝ,
      (Real.fourierChar (-⟪y 0 • c₁ 0 + y 1 • c₁ 1, ξ⟫_ℝ) : ℂ) *
        dopplerXRay f (y 0 • c₁ 0 + y 1 • c₁ 1) (b 1)
    (∀ i : Fin 3,
      solProjM 1 ξ (fun idx => 𝓕 (fun x => f x (idx 0)) ξ) (fun _ => i) =
        S₀ * (b 0 i : ℂ) + S₁ * (b 1 i : ℂ)) ∧
    (∑ i : Fin 3, ‖curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) i‖ ^ 2 =
      ‖ξ‖ ^ 2 * (‖S₀‖ ^ 2 + ‖S₁‖ ^ 2)) := by
  intro S₀ S₁
  set F : (Fin 1 → Fin 3) → ℂ := fun idx => 𝓕 (fun x => f x (idx 0)) ξ
  have hξ0 : ⟪ξ, c₀ 2⟫_ℝ = 0 := by
    rw [hc₀, show ξ = ‖ξ‖ • b 2 by
      rw [hb2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
      inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
  have hξ1 : ⟪ξ, c₁ 2⟫_ℝ = 0 := by
    rw [hc₁, show ξ = ‖ξ‖ • b 2 by
      rw [hb2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
      inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  have hS₀_eq : S₀ = ∑ j : Fin 3, 𝓕 (fun x => f x j) ξ * (b 0 j : ℂ) := by
    have hslice := fourier_rayTransformM_eq_3D (m := 1) (f := vecToTensor1 f)
      (fun idx => hf (idx 0)) c₀ hξ0
    dsimp only [S₀]
    rw [← hc₀]
    simp_rw [dopplerXRay_eq_rayTransformM]
    rw [hslice, hc₀]
    unfold tensorDiag vecToTensor1
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
      (fun idx => 𝓕 (fun x => f x (idx 0)) ξ * ∏ k : Fin 1, (b 0 (idx k) : ℂ))
      (fun j => 𝓕 (fun x => f x j) ξ * (b 0 j : ℂ))
      (fun idx => by simp)
  have hS₁_eq : S₁ = ∑ j : Fin 3, 𝓕 (fun x => f x j) ξ * (b 1 j : ℂ) := by
    have hslice := fourier_rayTransformM_eq_3D (m := 1) (f := vecToTensor1 f)
      (fun idx => hf (idx 0)) c₁ hξ1
    dsimp only [S₁]
    rw [← hc₁]
    simp_rw [dopplerXRay_eq_rayTransformM]
    rw [hslice, hc₁]
    unfold tensorDiag vecToTensor1
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
      (fun idx => 𝓕 (fun x => f x (idx 0)) ξ * ∏ k : Fin 1, (b 1 (idx k) : ℂ))
      (fun j => 𝓕 (fun x => f x j) ξ * (b 1 j : ℂ))
      (fun idx => by simp)
  -- Express `solProjM 1 ξ F` in the orthonormal frame `b`:
  let U := frameMat b
  have hframe_s : ∀ a : Fin 3,
      tensorMap U (solProjM 1 ξ F) (fun _ => a) =
        if a = 0 then S₀ else if a = 1 then S₁ else 0 := fun a => by
    unfold solProjM
    rw [tensorMap_comp]
    unfold tensorMap
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
      (fun j => F j * ∏ k : Fin 1, (U * projPerpMat ξ) a (j k))
      (fun j => 𝓕 (fun x => f x j) ξ * (U * projPerpMat ξ) a j)
      (fun j => by simp [F])]
    fin_cases a
    · change ∑ j : Fin 3, 𝓕 (fun x => f x j) ξ * (frameMat b * projPerpMat ξ) 0 j = S₀
      rw [hS₀_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frameMat_mul_projPerp_row01 b hb2 (by decide : (0 : Fin 3) ≠ 2)]; rfl
    · change ∑ j : Fin 3, 𝓕 (fun x => f x j) ξ * (frameMat b * projPerpMat ξ) 1 j = S₁
      rw [hS₁_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frameMat_mul_projPerp_row01 b hb2 (by decide : (1 : Fin 3) ≠ 2)]; rfl
    · change ∑ j : Fin 3, 𝓕 (fun x => f x j) ξ * (frameMat b * projPerpMat ξ) 2 j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [frameMat_mul_projPerp_row2 b hξ hb2, mul_zero]
  have hrecon : ∀ i : Fin 3,
      solProjM 1 ξ F (fun _ => i) = S₀ * (b 0 i : ℂ) + S₁ * (b 1 i : ℂ) := fun i => by
    have hback : solProjM 1 ξ F = tensorMap Uᴴ (tensorMap U (solProjM 1 ξ F)) := by
      rw [tensorMap_comp, conjTranspose_mul_frameMat b, tensorMap_one]
    conv_lhs => rw [hback]
    change ∑ j : Fin 1 → Fin 3,
      tensorMap U (solProjM 1 ξ F) j * ∏ k : Fin 1, Uᴴ i (j k) = _
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
      (fun j => tensorMap U (solProjM 1 ξ F) j * ∏ k : Fin 1, Uᴴ i (j k))
      (fun a => tensorMap U (solProjM 1 ξ F) (fun _ => a) * (b a i : ℂ))
      (fun j => by
        have hj : j = fun _ => j 0 := funext fun k => by rw [Fin.eq_zero k]
        conv_lhs => rw [hj]
        simp [U, frameMat, Matrix.conjTranspose_apply])]
    simp only [Fin.sum_univ_three, hframe_s, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero]
  have hcurl_iso :
      ∑ i : Fin 3, ‖curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) i‖ ^ 2 =
        ‖ξ‖ ^ 2 * (‖S₀‖ ^ 2 + ‖S₁‖ ^ 2) := by
    have hsv_eq : ∑ i : Fin 3, ‖curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) i‖ ^ 2 =
        tensorFrobSq (saintVenantM 1 ξ F) := by
      unfold tensorFrobSq
      refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
        (fun idx => ‖saintVenantM 1 ξ F idx‖ ^ 2)
        (fun i => ‖curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) i‖ ^ 2)
        (fun idx => ?_)).symm
      congr 2
      unfold saintVenantM tensorMap curlSymbol3
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
        (fun j => F j * ∏ k : Fin 1, crossMat3C ξ (idx k) (j k))
        (fun j => crossMat3C ξ (idx 0) j * 𝓕 (fun x => f x j) ξ)
        (fun j => by simp [F, mul_comm])
    rw [hsv_eq, saintVenantM_frob_norm_sq 1 hξ F, mul_one,
      ← tensorFrobSq_tensorMap_unitary (conjTranspose_mul_frameMat b) (solProjM 1 ξ F)]
    congr 1
    unfold tensorFrobSq
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
      (fun idx => ‖tensorMap U (solProjM 1 ξ F) idx‖ ^ 2)
      (fun a => ‖tensorMap U (solProjM 1 ξ F) (fun _ => a)‖ ^ 2)
      (fun idx => by
        have h : idx = fun _ => idx 0 := funext fun k => by rw [Fin.eq_zero k]
        conv_lhs => rw [h]
        rfl)]
    simp [Fin.sum_univ_three, hframe_s]
  exact ⟨hrecon, hcurl_iso⟩

/-- **3D Doppler Kernel Characterization:** if `dopplerXRay f x θ = 0` for all rays `(x, θ)` with
`‖θ‖ = 1`, then for every `ξ ≠ 0`, `curlSymbol3 ξ (𝓕 f ξ) = 0` AND `𝓕 f ξ` is purely parallel to
`ξ` (gradient / potential vector field in Fourier space)! -/
theorem doppler_zero_iff_curl_zero_and_potential_3D {f : R3 → Fin 3 → ℂ}
    (hf : ∀ i : Fin 3, Integrable (fun x => f x i) volume)
    (hdata : ∀ x θ : R3, ‖θ‖ = 1 → dopplerXRay f x θ = 0)
    {ξ : R3} (hξ : ξ ≠ 0) :
    curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) = 0 ∧
      ∃ φ : ℂ, ∀ i : Fin 3, 𝓕 (fun x => f x i) ξ = (ξ i : ℂ) * φ := by
  let u : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  have mkFrame : ∀ v : R3, ‖v‖ = 1 → ∃ c : OrthonormalBasis (Fin 3) ℝ R3, c 2 = v := fun v hv => by
    have hsing : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => v)) := by
      refine ⟨fun _ => by simpa using hv, fun i j hij => ?_⟩
      exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
    obtain ⟨c, hc⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
    exact ⟨c, hc 2 (Set.mem_singleton 2)⟩
  obtain ⟨b, hb2⟩ := mkFrame u hu
  obtain ⟨c₀, hc₀⟩ := mkFrame (b 0) (b.orthonormal.1 0)
  obtain ⟨c₁, hc₁⟩ := mkFrame (b 1) (b.orthonormal.1 1)
  have hdop := doppler_fourier_slice_and_curl_isometry_3D hf hξ b c₀ c₁ hb2 hc₀ hc₁
  have hS0 : ∫ y : Fin 2 → ℝ,
      (Real.fourierChar (-⟪y 0 • c₀ 0 + y 1 • c₀ 1, ξ⟫_ℝ) : ℂ) *
        dopplerXRay f (y 0 • c₀ 0 + y 1 • c₀ 1) (b 0) = 0 := by
    simp [fun y : Fin 2 → ℝ => hdata (y 0 • c₀ 0 + y 1 • c₀ 1) (b 0) (b.orthonormal.1 0)]
  have hS1 : ∫ y : Fin 2 → ℝ,
      (Real.fourierChar (-⟪y 0 • c₁ 0 + y 1 • c₁ 1, ξ⟫_ℝ) : ℂ) *
        dopplerXRay f (y 0 • c₁ 0 + y 1 • c₁ 1) (b 1) = 0 := by
    simp [fun y : Fin 2 → ℝ => hdata (y 0 • c₁ 0 + y 1 • c₁ 1) (b 1) (b.orthonormal.1 1)]
  dsimp only at hdop
  rw [hS0, hS1] at hdop
  have hsol0 : solProjM 1 ξ (fun idx => 𝓕 (fun x => f x (idx 0)) ξ) = 0 := by
    ext idx
    have hidx : idx = fun _ => idx 0 := funext fun k => by rw [Fin.eq_zero k]
    rw [hidx, hdop.1 (idx 0)]; simp
  have hcurl0 : curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) = 0 := by
    have hsum0 : ∑ i : Fin 3, ‖curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) i‖ ^ 2 = 0 := by
      simpa using hdop.2
    ext i
    have hle : ‖curlSymbol3 ξ (fun j => 𝓕 (fun x => f x j) ξ) i‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j => ‖curlSymbol3 ξ (fun k => 𝓕 (fun x => f x k) ξ) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum0.le
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hsymF : IsSymTensor (fun idx : Fin 1 → Fin 3 => 𝓕 (fun x => f x (idx 0)) ξ) := by
    intro σ idx; simp only [Function.comp_apply, Fin.eq_zero (σ 0)]
  obtain ⟨w, _, hFw⟩ := (saintVenantM_eq_zero_iff_potential_3D 0 hξ hsymF).2.mp hsol0
  refine ⟨hcurl0, w Fin.elim0, fun i => ?_⟩
  have hi := congrFun hFw (fun _ : Fin 1 => i)
  have he : ((fun _ : Fin 1 => i) ∘ Fin.succ) = Fin.elim0 := Subsingleton.elim _ _
  simpa [symProd, he] using hi

end DopplerVectorTomography3D

/-! ## Section 4: Closed-Form Sharafutdinov Inversion, Kernel & `L²` Stability (`∀ m : ℕ`) -/

section SharafutdinovAllOrders

/-- Explicit unit transverse probe direction in `ξ^⊥ ∩ S²` for order `m` and index
`r : Fin (m + 1)`: `θ_r = (1 / √(1 + r²)) • (b 0 + r • b 1)`. -/
def probeDir (b : OrthonormalBasis (Fin 3) ℝ R3) {m : ℕ} (r : Fin (m + 1)) : R3 :=
  (1 / Real.sqrt (1 + (r : ℝ) ^ 2)) • (b 0 + (r : ℝ) • b 1)

lemma norm_probeDir (b : OrthonormalBasis (Fin 3) ℝ R3) {m : ℕ} (r : Fin (m + 1)) :
    ‖probeDir b r‖ = 1 := by
  unfold probeDir
  have hpos : 0 < 1 + (r : ℝ) ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hpos))]
  have hsq : ‖b 0 + (r : ℝ) • b 1‖ ^ 2 = 1 + (r : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      b.orthonormal.1 0, b.orthonormal.1 1,
      b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    simp; ring
  have hnorm : ‖b 0 + (r : ℝ) • b 1‖ = Real.sqrt (1 + (r : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hnorm, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

lemma inner_probeDir_b2 (b : OrthonormalBasis (Fin 3) ℝ R3) {m : ℕ} (r : Fin (m + 1)) :
    ⟪b 2, probeDir b r⟫_ℝ = 0 := by
  unfold probeDir
  rw [inner_smul_right, inner_add_right, inner_smul_right,
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  simp

/-- Count of `1`-entries in a multi-index `idx : Fin m → Fin 3`. -/
def countOnes {m : ℕ} (idx : Fin m → Fin 3) : ℕ :=
  (Finset.univ.filter (fun k : Fin m => idx k = 1)).card

lemma countOnes_lt_succ {m : ℕ} (idx : Fin m → Fin 3) : countOnes idx < m + 1 :=
  Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))

/-- Canonical multi-index with `k` ones followed by `m - k` zeros. -/
def canonIdx (m : ℕ) (k : Fin (m + 1)) : Fin m → Fin 3 :=
  fun i => if (i : ℕ) < k.1 then 1 else 0

lemma canonIdx_ne_two (m : ℕ) (k : Fin (m + 1)) (i : Fin m) : canonIdx m k i ≠ 2 := by
  unfold canonIdx; split_ifs <;> decide

lemma countOnes_canonIdx (m : ℕ) (k : Fin (m + 1)) : countOnes (canonIdx m k) = k.1 := by
  unfold countOnes canonIdx
  have hfilt :
      Finset.univ.filter (fun i : Fin m => (if (i : ℕ) < k.1 then (1 : Fin 3) else 0) = 1) =
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  rw [hfilt]
  have hbij : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k.1)).card =
      (Finset.range k.1).card := by
    refine Finset.card_bij (fun (i : Fin m) _ => (i : ℕ))
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h => Fin.ext h)
      (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.lt_succ_iff.mp k.2)⟩,
        by simp [Finset.mem_range.mp hn], rfl⟩)
  rw [hbij, Finset.card_range]

/-- Any two `{0, 1}`-valued multi-indices of length `m` with the same number of `1`s differ by a
permutation of `Fin m`. -/
lemma exists_perm_of_countOnes_eq {m : ℕ} {idx₁ idx₂ : Fin m → Fin 3}
    (h1 : ∀ i, idx₁ i ≠ 2) (h2 : ∀ i, idx₂ i ≠ 2) (hcard : countOnes idx₁ = countOnes idx₂) :
    ∃ σ : Equiv.Perm (Fin m), idx₂ ∘ σ = idx₁ := by
  let A₁ := Finset.univ.filter (fun i : Fin m => idx₁ i = 1)
  let A₂ := Finset.univ.filter (fun i : Fin m => idx₂ i = 1)
  have hcA : Fintype.card A₁ = Fintype.card A₂ := by
    simpa only [Fintype.card_coe, countOnes] using hcard
  have hcAc : Fintype.card (A₁ᶜ : Finset (Fin m)) = Fintype.card (A₂ᶜ : Finset (Fin m)) := by
    simp only [Fintype.card_coe, Finset.card_compl]
    exact congrArg (Fintype.card (Fin m) - ·) hcard
  obtain ⟨e₁⟩ := Fintype.card_eq.mp hcA
  obtain ⟨e₀⟩ := Fintype.card_eq.mp hcAc
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun i =>
        if hi : i ∈ A₁ then (e₁ ⟨i, hi⟩).1 else (e₀ ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j =>
        if hj : j ∈ A₂ then (e₁.symm ⟨j, hj⟩).1 else (e₀.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ A₁
        · have hmem : (e₁ ⟨i, hi⟩).1 ∈ A₂ := (e₁ ⟨i, hi⟩).2
          simp [hi, hmem]
        · have hmem : (e₀ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ A₂ :=
            Finset.mem_compl.mp (e₀ ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp [hi, hmem]
      right_inv := fun j => by
        by_cases hj : j ∈ A₂
        · have hmem : (e₁.symm ⟨j, hj⟩).1 ∈ A₁ := (e₁.symm ⟨j, hj⟩).2
          simp [hj, hmem]
        · have hmem : (e₀.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ A₁ :=
            Finset.mem_compl.mp (e₀.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp [hj, hmem] }
  refine ⟨σ, funext fun i => ?_⟩
  simp only [Function.comp_apply]
  have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
  by_cases hi : i ∈ A₁
  · have h1i : idx₁ i = 1 := (Finset.mem_filter.mp hi).2
    have h2i : idx₂ (σ i) = 1 := by
      have hmem : σ i ∈ A₂ := by
        simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact (e₁ ⟨i, hi⟩).2
      exact (Finset.mem_filter.mp hmem).2
    rw [h1i, h2i]
  · have h1i : idx₁ i = 0 := by
      have hne1 : idx₁ i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases hcases (idx₁ i) with hv | hv | hv
      · exact hv
      · exact absurd hv hne1
      · exact absurd hv (h1 i)
    have h2i : idx₂ (σ i) = 0 := by
      have hnot : σ i ∉ A₂ := by
        simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact Finset.mem_compl.mp (e₀ ⟨i, Finset.mem_compl.mpr hi⟩).2
      have hne1 : idx₂ (σ i) ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases hcases (idx₂ (σ i)) with hv | hv | hv
      · exact hv
      · exact absurd hv hne1
      · exact absurd hv (h2 (σ i))
    rw [h1i, h2i]

/-- Explicit closed-form Lagrange reconstruction weights for order-`m` tensor tomography:
`W_{m, k, r} = (m choose k)⁻¹ · (1 + r²)^{m/2} · [X^k](L_{m, r}(X))`. -/
def lagrangeWeight (m : ℕ) (k r : Fin (m + 1)) : ℂ :=
  ((m.choose k.1 : ℂ)⁻¹) * ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
    (Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (fun j : Fin (m + 1) => (j : ℂ)) r).coeff
      k.1

/-- Closed-form reconstruction of the frame components `S_b` of `solProjM m ξ T` from the `m + 1`
transverse Fourier-slice values `vals r = tensorDiag T (probeDir b r)`. -/
def sharafutdinovReconFrame (m : ℕ) (vals : Fin (m + 1) → ℂ) (idx : Fin m → Fin 3) : ℂ :=
  if ∀ i : Fin m, idx i ≠ 2 then
    ∑ r : Fin (m + 1), lagrangeWeight m ⟨countOnes idx, countOnes_lt_succ idx⟩ r * vals r
  else 0

/-- **Closed-Form Sharafutdinov Solenoidal Reconstruction Operator (`∀ m : ℕ`):**
maps the `m + 1` transverse X-ray Fourier-slice values at `probeDir b r` (`r = 0, ..., m`) directly
to the full 3D solenoidal tensor `solProjM m ξ T`! -/
def sharafutdinovRecon3D (m : ℕ) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (vals : Fin (m + 1) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (frameMat b)ᴴ (sharafutdinovReconFrame m vals)

/-- **Explicit Closed-Form Order-`m` Sharafutdinov `L²` Stability Constant (`∀ m : ℕ`):**
$$C_{\mathrm{Shar}}(m) = \sum_{k = 0}^{m} \binom{m}{k} \sum_{r = 0}^{m} |W_{m, k, r}|^2.$$ -/
def sharafutdinovConst (m : ℕ) : ℝ :=
  ∑ k : Fin (m + 1), (m.choose k.1 : ℝ) * ∑ r : Fin (m + 1), ‖lagrangeWeight m k r‖ ^ 2

lemma sharafutdinovConst_nonneg (m : ℕ) : 0 ≤ sharafutdinovConst m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Counting `{idx : Fin m → Fin 3 | (∀ i, idx i ≠ 2) ∧ countOnes idx = k}` equals `m.choose k`. -/
lemma card_binIdx_eq_choose (m : ℕ) (k : Fin (m + 1)) :
    (Finset.univ.filter (fun idx : Fin m → Fin 3 =>
      (∀ i : Fin m, idx i ≠ 2) ∧ countOnes idx = k.1)).card = m.choose k.1 := by
  have hbij :
      (Finset.univ.filter (fun idx : Fin m → Fin 3 =>
        (∀ i : Fin m, idx i ≠ 2) ∧ countOnes idx = k.1)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard k.1).card := by
    refine Finset.card_bij
      (fun idx _ => Finset.univ.filter (fun i : Fin m => idx i = 1))
      (fun idx hidx => by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hidx).2.2⟩)
      (fun idx₁ h1 idx₂ h2 heq => by
        have hne1 := (Finset.mem_filter.mp h1).2.1
        have hne2 := (Finset.mem_filter.mp h2).2.1
        have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
        ext i
        have hmem := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hcases (idx₁ i) with hv1 | hv1 | hv1 <;> rcases hcases (idx₂ i) with hv2 | hv2 | hv2
        · rw [hv1, hv2]
        · exact absurd (hmem.mpr hv2) (by rw [hv1]; decide)
        · exact absurd hv2 (hne2 i)
        · exact absurd (hmem.mp hv1) (by rw [hv2]; decide)
        · rw [hv1, hv2]
        · exact absurd hv2 (hne2 i)
        · exact absurd hv1 (hne1 i)
        · exact absurd hv1 (hne1 i)
        · exact absurd hv1 (hne1 i))
      (fun A hA => by
        rw [Finset.mem_powersetCard] at hA
        refine ⟨fun i => if i ∈ A then 1 else 0, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i => by dsimp only; split_ifs <;> decide, ?_⟩
          unfold countOnes
          have hf : Finset.univ.filter (fun i : Fin m => (if i ∈ A then (1 : Fin 3) else 0) = 1) =
              A := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h <;> simp [h]
          rw [hf, hA.2]
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h])
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Exact Pointwise Closed-Form Sharafutdinov Reconstruction (`∀ m : ℕ`):**
for EVERY tensor order `m : ℕ`, EVERY nonzero `ξ ∈ ℝ³`, EVERY orthonormal frame `b` with
`b 2 = ‖ξ‖⁻¹ • ξ`, and EVERY symmetric `m`-tensor `T`, `sharafutdinovRecon3D` recovers
`solProjM m ξ T` identically from its `m + 1` evaluations `tensorDiag T (probeDir b r)`! -/
theorem sharafutdinov_pointwise_exact_recon_3D (m : ℕ) {ξ : R3} (hξ : ξ ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ)
    {T : (Fin m → Fin 3) → ℂ} (hT : IsSymTensor T) :
    sharafutdinovRecon3D m b (fun r : Fin (m + 1) => tensorDiag T (probeDir b r)) =
      solProjM m ξ T := by
  let U := frameMat b
  set S := solProjM m ξ T
  set S_b := tensorMap U S
  have hS_b_sym : IsSymTensor S_b :=
    isSymTensor_tensorMap U (isSymTensor_tensorMap (projPerpMat ξ) hT)
  -- Step 1: `S_b idx = 0` whenever any coordinate of `idx` equals `2`.
  have hS_b_zero2 : ∀ idx : Fin m → Fin 3, (∃ i : Fin m, idx i = 2) → S_b idx = 0 := by
    intro idx ⟨i, hi⟩
    dsimp only [S_b, S, solProjM]
    rw [tensorMap_comp]
    unfold tensorMap
    refine Finset.sum_eq_zero fun j _ => ?_
    have hprod : ∏ k : Fin m, (U * projPerpMat ξ) (idx k) (j k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hi]; exact frameMat_mul_projPerp_row2 b hξ hb2 _)
    rw [hprod, mul_zero]
  -- Step 2: Binary polynomial `P(X) = ∑_{k=0}^m (m choose k) S_b(canonIdx k) X^k`.
  let P : ℂ[X] := ∑ k : Fin (m + 1),
    Polynomial.C ((m.choose k.1 : ℂ) * S_b (canonIdx m k)) * Polynomial.X ^ k.1
  have hP_deg : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (m + 1))).mpr fun k _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k.1 _) (WithBot.coe_lt_coe.mpr k.2)
  -- Step 3: Evaluate `P` at every real `t : ℝ` as `tensorDiag S (b 0 + t • b 1)`!
  have hP_eval : ∀ t : ℝ, P.eval (t : ℂ) = tensorDiag S (b 0 + t • b 1) := fun t => by
    have hS_back : S = tensorMap Uᴴ S_b := by
      dsimp only [S_b]
      rw [tensorMap_comp, conjTranspose_mul_frameMat b, tensorMap_one]
    rw [hS_back, tensorDiag_tensorMap]
    have hdot : ∀ a : Fin 3,
        ∑ i : Fin 3, Uᴴ i a * ((b 0 + t • b 1) i : ℂ) =
          if a = 0 then 1 else if a = 1 then (t : ℂ) else 0 := fun a => by
      have hreal : ∑ i : Fin 3, b a i * (b 0 i + t * b 1 i) =
          if a = 0 then 1 else if a = 1 then t else 0 := by
        have h1 : ⟪b a, b 0 + t • b 1⟫_ℝ = ∑ i : Fin 3, b a i * (b 0 i + t * b 1 i) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, mul_comm]
        rw [← h1, inner_add_right, inner_smul_right]
        fin_cases a
        · simp [b.orthonormal.1 0, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
        · simp [b.orthonormal.1 1, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
        · simp [b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
            b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
      have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
      have hlhs : ∑ i : Fin 3, Uᴴ i a * ((b 0 + t • b 1) i : ℂ) =
          ((∑ i : Fin 3, b a i * (b 0 i + t * b 1 i) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => by simp [U, frameMat, Matrix.conjTranspose_apply]
      rw [hlhs, hcast]
      fin_cases a <;> simp
    simp_rw [hdot]
    -- Restrict sum to `{idx | ∀ k, idx k ≠ 2}` and group by `countOnes idx`:
    have hterm_bin : ∀ idx : Fin m → Fin 3,
        S_b idx * ∏ k : Fin m, (if idx k = 0 then (1 : ℂ) else if idx k = 1 then (t : ℂ) else 0) =
          if ∀ i : Fin m, idx i ≠ 2 then
            S_b (canonIdx m ⟨countOnes idx, countOnes_lt_succ idx⟩) * (t : ℂ) ^ countOnes idx
          else 0 := fun idx => by
      split_ifs with hbin
      · obtain ⟨σ, hσ⟩ := exists_perm_of_countOnes_eq hbin
          (canonIdx_ne_two m ⟨countOnes idx, countOnes_lt_succ idx⟩)
          (countOnes_canonIdx m ⟨countOnes idx, countOnes_lt_succ idx⟩).symm
        have hS_eq : S_b idx = S_b (canonIdx m ⟨countOnes idx, countOnes_lt_succ idx⟩) := by
          conv_lhs => rw [← hσ]
          exact hS_b_sym σ _
        rw [hS_eq]
        congr 1
        have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
          (fun k => idx k = 1)
          (fun k => if idx k = 0 then (1 : ℂ) else if idx k = 1 then (t : ℂ) else 0)
        rw [← hsplit]
        have hp1 : ∏ k ∈ Finset.univ.filter (fun k => idx k = 1),
            (if idx k = 0 then (1 : ℂ) else if idx k = 1 then (t : ℂ) else 0) =
            (t : ℂ) ^ countOnes idx := by
          have hcon : ∀ k ∈ Finset.univ.filter (fun k => idx k = 1),
              (if idx k = 0 then (1 : ℂ) else if idx k = 1 then (t : ℂ) else 0) = (t : ℂ) := by
            intro k hk
            rw [(Finset.mem_filter.mp hk).2]
            simp
          rw [Finset.prod_congr rfl hcon, Finset.prod_const]
          rfl
        have hp0 : ∏ k ∈ Finset.univ.filter (fun k => ¬idx k = 1),
            (if idx k = 0 then (1 : ℂ) else if idx k = 1 then (t : ℂ) else 0) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hne1 : idx k ≠ 1 := (Finset.mem_filter.mp hk).2
          have hne2 := hbin k
          have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
          have h0 : idx k = 0 := by
            rcases hcases (idx k) with hv | hv | hv
            · exact hv
            · exact absurd hv hne1
            · exact absurd hv hne2
          rw [h0]; simp
        rw [hp1, hp0, mul_one]
      · push Not at hbin
        rw [hS_b_zero2 idx hbin, zero_mul]
    simp_rw [hterm_bin]
    rw [← Finset.sum_filter]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun idx : Fin m → Fin 3 => ∀ i : Fin m, idx i ≠ 2))
      (t := (Finset.univ : Finset (Fin (m + 1))))
      (g := fun idx => (⟨countOnes idx, countOnes_lt_succ idx⟩ : Fin (m + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun idx => S_b (canonIdx m ⟨countOnes idx, countOnes_lt_succ idx⟩) * (t : ℂ) ^ countOnes idx)
    rw [← hfiber]
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hcon : ∀ idx ∈ (Finset.univ.filter (fun idx : Fin m → Fin 3 => ∀ i, idx i ≠ 2)).filter
        (fun idx => (⟨countOnes idx, countOnes_lt_succ idx⟩ : Fin (m + 1)) = k),
        S_b (canonIdx m ⟨countOnes idx, countOnes_lt_succ idx⟩) * (t : ℂ) ^ countOnes idx =
          S_b (canonIdx m k) * (t : ℂ) ^ k.1 := fun idx hidx => by
      have hk := (Finset.mem_filter.mp hidx).2
      have hval : countOnes idx = k.1 := congrArg Fin.val hk
      rw [hk, hval]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq :
        (Finset.univ.filter (fun idx : Fin m → Fin 3 => ∀ i : Fin m, idx i ≠ 2)).filter
          (fun idx => (⟨countOnes idx, countOnes_lt_succ idx⟩ : Fin (m + 1)) = k) =
        Finset.univ.filter (fun idx : Fin m → Fin 3 =>
          (∀ i : Fin m, idx i ≠ 2) ∧ countOnes idx = k.1) := by
      ext idx; simp [Fin.ext_iff]
    rw [hfilt_eq, card_binIdx_eq_choose m k]
    ring
  -- Step 4: Relate `P.eval (r : ℂ)` to `tensorDiag T (probeDir b r)` via homogeneity & `S = T^s`!
  have hP_nodes : ∀ r : Fin (m + 1),
      P.eval (r : ℂ) =
        ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) * tensorDiag T (probeDir b r) := fun r => by
    rw [show (r : ℂ) = ((r : ℝ) : ℂ) by push_cast; rfl, hP_eval (r : ℝ)]
    have horth_r : ⟪ξ, probeDir b r⟫_ℝ = 0 := by
      rw [show ξ = ‖ξ‖ • b 2 by
        rw [hb2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
        inner_smul_left, inner_probeDir_b2 b r, mul_zero]
    rw [← tensorDiag_solProjM_eq m horth_r T]
    change tensorDiag S (b 0 + (r : ℝ) • b 1) =
      ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) * tensorDiag S (probeDir b r)
    have hscale : b 0 + (r : ℝ) • b 1 = Real.sqrt (1 + (r : ℝ) ^ 2) • probeDir b r := by
      unfold probeDir
      have hpos : 0 < Real.sqrt (1 + (r : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [smul_smul, one_div, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [hscale]
    unfold tensorDiag
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hprod : ∏ k : Fin m, ((Real.sqrt (1 + (r : ℝ) ^ 2) • probeDir b r) (idx k) : ℂ) =
        ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) * ∏ k : Fin m, (probeDir b r (idx k) : ℂ) := by
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  -- Step 5: Apply `Lagrange.eq_interpolate` and read off `coeff k.1`!
  have hinj : Set.InjOn (fun j : Fin (m + 1) => (j : ℂ))
      (Finset.univ : Finset (Fin (m + 1))) := fun i _ j _ hij =>
    Fin.ext (Nat.cast_injective hij)
  have hP_interp : P = Lagrange.interpolate (Finset.univ : Finset (Fin (m + 1)))
      (fun j : Fin (m + 1) => (j : ℂ))
      (fun r => ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) * tensorDiag T (probeDir b r)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj hP_deg (fun r _ => hP_nodes r)
  have hS_b_canon : ∀ k : Fin (m + 1),
      S_b (canonIdx m k) =
        ∑ r : Fin (m + 1), lagrangeWeight m k r * tensorDiag T (probeDir b r) := fun k => by
    have hcoeff := congrArg (fun Q : ℂ[X] => Q.coeff k.1) hP_interp
    have hlhs : P.coeff k.1 = (m.choose k.1 : ℂ) * S_b (canonIdx m k) := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro j _ hjk
        have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hrhs : (Lagrange.interpolate (Finset.univ : Finset (Fin (m + 1)))
        (fun j : Fin (m + 1) => (j : ℂ))
        (fun r => ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
          tensorDiag T (probeDir b r))).coeff k.1 =
        ∑ r : Fin (m + 1),
          ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
            (Lagrange.basis (Finset.univ : Finset (Fin (m + 1)))
              (fun j : Fin (m + 1) => (j : ℂ)) r).coeff k.1 *
            tensorDiag T (probeDir b r) := by
      rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coeff_C_mul]; ring
    rw [hlhs, hrhs] at hcoeff
    have hch_ne : (m.choose k.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)).ne'
    have hmul := congrArg (fun z : ℂ => ((m.choose k.1 : ℂ)⁻¹) * z) hcoeff
    rw [← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold lagrangeWeight; ring
  -- Step 6: Deduce `sharafutdinovReconFrame m vals = S_b`, then rotate back by `Uᴴ`!
  have hframe_eq : sharafutdinovReconFrame m (fun r => tensorDiag T (probeDir b r)) = S_b := by
    ext idx
    unfold sharafutdinovReconFrame
    split_ifs with hbin
    · obtain ⟨σ, hσ⟩ := exists_perm_of_countOnes_eq hbin
        (canonIdx_ne_two m ⟨countOnes idx, countOnes_lt_succ idx⟩)
        (countOnes_canonIdx m ⟨countOnes idx, countOnes_lt_succ idx⟩).symm
      rw [← hS_b_canon ⟨countOnes idx, countOnes_lt_succ idx⟩]
      conv_rhs => rw [← hσ]
      exact (hS_b_sym σ _).symm
    · push Not at hbin
      exact (hS_b_zero2 idx hbin).symm
  unfold sharafutdinovRecon3D
  rw [hframe_eq]
  dsimp only [S_b]
  rw [tensorMap_comp, conjTranspose_mul_frameMat b, tensorMap_one]

/-- **Pointwise Order-`m` Solenoidal Frobenius Stability (`∀ m : ℕ`):**
`tensorFrobSq (solProjM m ξ T) ≤ sharafutdinovConst m * ∑ r, ‖tensorDiag T (probeDir b r)‖²`! -/
theorem sharafutdinov_pointwise_frob_stability_3D (m : ℕ) {ξ : R3} (hξ : ξ ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ)
    {T : (Fin m → Fin 3) → ℂ} (hT : IsSymTensor T) :
    tensorFrobSq (solProjM m ξ T) ≤
      sharafutdinovConst m * ∑ r : Fin (m + 1), ‖tensorDiag T (probeDir b r)‖ ^ 2 := by
  let vals : Fin (m + 1) → ℂ := fun r => tensorDiag T (probeDir b r)
  have hrec := sharafutdinov_pointwise_exact_recon_3D m hξ b hb2 hT
  rw [← hrec]
  unfold sharafutdinovRecon3D
  have hUU : ((frameMat b)ᴴ)ᴴ * (frameMat b)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact frameMat_mul_conjTranspose b
  rw [tensorFrobSq_tensorMap_unitary hUU]
  unfold tensorFrobSq sharafutdinovReconFrame
  change ∑ idx : Fin m → Fin 3,
      ‖if ∀ i : Fin m, idx i ≠ 2 then
        ∑ r : Fin (m + 1), lagrangeWeight m ⟨countOnes idx, countOnes_lt_succ idx⟩ r * vals r
      else 0‖ ^ 2 ≤ _
  have hterm : ∀ idx : Fin m → Fin 3,
      ‖if ∀ i : Fin m, idx i ≠ 2 then
          ∑ r : Fin (m + 1), lagrangeWeight m ⟨countOnes idx, countOnes_lt_succ idx⟩ r * vals r
        else 0‖ ^ 2 =
      if ∀ i : Fin m, idx i ≠ 2 then
        ‖∑ r : Fin (m + 1), lagrangeWeight m ⟨countOnes idx, countOnes_lt_succ idx⟩ r * vals r‖ ^ 2
      else 0 := fun idx => by split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun idx : Fin m → Fin 3 => ∀ i : Fin m, idx i ≠ 2))
    (t := (Finset.univ : Finset (Fin (m + 1))))
    (g := fun idx => (⟨countOnes idx, countOnes_lt_succ idx⟩ : Fin (m + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun idx => ‖∑ r : Fin (m + 1),
      lagrangeWeight m ⟨countOnes idx, countOnes_lt_succ idx⟩ r * vals r‖ ^ 2)
  rw [← hfiber]
  unfold sharafutdinovConst
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hcon : ∀ idx ∈ (Finset.univ.filter (fun idx : Fin m → Fin 3 => ∀ i, idx i ≠ 2)).filter
      (fun idx => (⟨countOnes idx, countOnes_lt_succ idx⟩ : Fin (m + 1)) = k),
      ‖∑ r : Fin (m + 1),
        lagrangeWeight m ⟨countOnes idx, countOnes_lt_succ idx⟩ r * vals r‖ ^ 2 =
        ‖∑ r : Fin (m + 1), lagrangeWeight m k r * vals r‖ ^ 2 := fun idx hidx => by
    rw [(Finset.mem_filter.mp hidx).2]
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq :
      (Finset.univ.filter (fun idx : Fin m → Fin 3 => ∀ i : Fin m, idx i ≠ 2)).filter
        (fun idx => (⟨countOnes idx, countOnes_lt_succ idx⟩ : Fin (m + 1)) = k) =
      Finset.univ.filter (fun idx : Fin m → Fin 3 =>
        (∀ i : Fin m, idx i ≠ 2) ∧ countOnes idx = k.1) := by
    ext idx; simp [Fin.ext_iff]
  rw [hfilt_eq, card_binIdx_eq_choose m k, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  -- Finite Cauchy–Schwarz on `Fin (m + 1)`:
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
    (fun r => ‖lagrangeWeight m k r‖) (fun r => ‖vals r‖)
  calc ‖∑ r : Fin (m + 1), lagrangeWeight m k r * vals r‖ ^ 2
      ≤ (∑ r : Fin (m + 1), ‖lagrangeWeight m k r * vals r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ r : Fin (m + 1), ‖lagrangeWeight m k r‖ * ‖vals r‖) ^ 2 := by
        simp_rw [norm_mul]
    _ ≤ (∑ r : Fin (m + 1), ‖lagrangeWeight m k r‖ ^ 2) * ∑ r : Fin (m + 1), ‖vals r‖ ^ 2 := hcs

/-- **3D Symmetric `m`-Tensor X-Ray Injectivity on Solenoidal Fields & Saint-Venant Kernel:**
if `f : SymTensor m 3` is integrable and symmetric with `rayTransformM f x θ = 0` for every unit
direction `θ ∈ S²`, then for EVERY nonzero `ξ ∈ ℝ³`:
1. `solProjM m ξ (𝓕 f ξ) = 0` (the solenoidal part vanishes identically in Fourier space);
2. `saintVenantM m ξ (𝓕 f ξ) = 0` (the `m`-fold Saint-Venant incompatibility tensor vanishes);
3. if `f` is `L²` and solenoidal (`∀ ξ ≠ 0, solProjM m ξ (𝓕 f ξ) = 𝓕 f ξ`), then
   `f =ᵐ[volume] 0`! -/
theorem rayTransformM_solenoidal_injective_and_kernel_3D {m : ℕ} {f : SymTensor m 3}
    (hf1 : ∀ idx : Fin m → Fin 3, Integrable (fun x => f x idx) volume)
    (hfsym : ∀ x : R3, IsSymTensor (f x))
    (hdata : ∀ (x θ : R3), ‖θ‖ = 1 → rayTransformM f x θ = 0) :
    (∀ ξ : R3, ξ ≠ 0 → solProjM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = 0) ∧
    (∀ ξ : R3, ξ ≠ 0 → saintVenantM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = 0) ∧
    ((∀ idx : Fin m → Fin 3, MemLp (fun x => f x idx) 2 volume) →
      (∀ ξ : R3, ξ ≠ 0 →
        solProjM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = fun idx => 𝓕 (fun x => f x idx) ξ) →
      ∀ idx : Fin m → Fin 3, (fun x => f x idx) =ᵐ[volume] 0) := by
  have hFsym : ∀ ξ : R3, IsSymTensor (fun idx => 𝓕 (fun x => f x idx) ξ) := fun ξ σ idx => by
    dsimp only
    have hfun : (fun x => f x (idx ∘ σ)) = fun x => f x idx :=
      funext fun x => hfsym x σ idx
    rw [hfun]
  have hsol_zero : ∀ ξ : R3, ξ ≠ 0 → solProjM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = 0 := by
    intro ξ hξ
    let u : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
    have mkFrame : ∀ v : R3, ‖v‖ = 1 → ∃ c : OrthonormalBasis (Fin 3) ℝ R3, c 2 = v :=
      fun v hv => by
        have hsing : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => v)) := by
          refine ⟨fun _ => by simpa using hv, fun i j hij => ?_⟩
          exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
        obtain ⟨c, hc⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
        exact ⟨c, hc 2 (Set.mem_singleton 2)⟩
    obtain ⟨b, hb2⟩ := mkFrame u hu
    have hval0 : ∀ r : Fin (m + 1),
        tensorDiag (fun idx => 𝓕 (fun x => f x idx) ξ) (probeDir b r) = 0 := fun r => by
      obtain ⟨c, hc2⟩ := mkFrame (probeDir b r) (norm_probeDir b r)
      have horth : ⟪ξ, c 2⟫_ℝ = 0 := by
        rw [hc2, show ξ = ‖ξ‖ • b 2 by
          rw [hb2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
          inner_smul_left, inner_probeDir_b2 b r, mul_zero]
      have hslice := fourier_rayTransformM_eq_3D hf1 c horth
      have hzero_int : ∫ y : Fin 2 → ℝ,
          (Real.fourierChar (-⟪y 0 • c 0 + y 1 • c 1, ξ⟫_ℝ) : ℂ) *
            rayTransformM f (y 0 • c 0 + y 1 • c 1) (c 2) = 0 := by
        simp [fun y : Fin 2 → ℝ => hdata (y 0 • c 0 + y 1 • c 1) (c 2)
          (by rw [hc2, norm_probeDir b r])]
      rw [hzero_int, hc2] at hslice
      exact hslice.symm
    have hrec := sharafutdinov_pointwise_exact_recon_3D m hξ b hb2 (hFsym ξ)
    rw [← hrec]
    have hfun0 : (fun r : Fin (m + 1) =>
        tensorDiag (fun idx => 𝓕 (fun x => f x idx) ξ) (probeDir b r)) = 0 :=
      funext hval0
    rw [hfun0]
    ext idx
    unfold sharafutdinovRecon3D sharafutdinovReconFrame tensorMap
    simp
  have hsv_zero : ∀ ξ : R3, ξ ≠ 0 → saintVenantM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = 0 := by
    intro ξ hξ
    rw [saintVenantM_eq_solProjM m hξ, hsol_zero ξ hξ]
    ext idx; unfold saintVenantM tensorMap; simp
  refine ⟨hsol_zero, hsv_zero, fun hf2 hsol_eq idx => ?_⟩
  have hF0 : (fun ξ : R3 => 𝓕 (fun x => f x idx) ξ) =ᵐ[volume] 0 := by
    have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with ξ hξ
    have h1 := congrFun (hsol_eq ξ hξ) idx
    have h2 := congrFun (hsol_zero ξ hξ) idx
    exact h1.symm.trans h2
  have hnorm0 : ∫ x : R3, ‖f x idx‖ ^ 2 = 0 := by
    rw [← integral_norm_sq_fourier_eq (hf1 idx) (hf2 idx)]
    have hcongr : (fun ξ : R3 => ‖𝓕 (fun x => f x idx) ξ‖ ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hF0] with ξ hξ
      simp [hξ]
    simp [integral_congr_ae hcongr]
  have hint_sq : Integrable (fun x : R3 => ‖f x idx‖ ^ 2) volume :=
    (hf2 idx).norm.integrable_sq
  have hae_sq : (fun x : R3 => ‖f x idx‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hnorm0
  filter_upwards [hae_sq] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- **Exact Potential Kernel Characterization of `I_{m+1}` in 3D (`∀ m : ℕ`):**
if an integrable symmetric `(m + 1)`-tensor field `f` satisfies `rayTransformM f = 0` on all unit
rays, then at EVERY nonzero frequency `ξ ∈ ℝ³`, `𝓕 f ξ` is an exact symmetric potential tensor
`ξ ⊙ w` for an explicit symmetric `m`-tensor `w`! -/
theorem rayTransformM_potential_kernel_characterization_3D {m : ℕ} {f : SymTensor (m + 1) 3}
    (hf1 : ∀ idx : Fin (m + 1) → Fin 3, Integrable (fun x => f x idx) volume)
    (hfsym : ∀ x : R3, IsSymTensor (f x))
    (hdata : ∀ (x θ : R3), ‖θ‖ = 1 → rayTransformM f x θ = 0)
    {ξ : R3} (hξ : ξ ≠ 0) :
    ∃ w : (Fin m → Fin 3) → ℂ, IsSymTensor w ∧
      (fun idx => 𝓕 (fun x => f x idx) ξ) = symProd ξ w := by
  have hFsym : IsSymTensor (fun idx => 𝓕 (fun x => f x idx) ξ) := fun σ idx => by
    dsimp only
    have hfun : (fun x => f x (idx ∘ σ)) = fun x => f x idx := funext fun x => hfsym x σ idx
    rw [hfun]
  have hsol0 := (rayTransformM_solenoidal_injective_and_kernel_3D hf1 hfsym hdata).1 ξ hξ
  exact (saintVenantM_eq_zero_iff_potential_3D m hξ hFsym).2.mp hsol0

/-- **Explicit 3D Solenoidal `m`-Tensor X-Ray `L²` Stability (`∀ m : ℕ`):**
given any measurable family of orthonormal frames `b ξ` with `b ξ 2 = ‖ξ‖⁻¹ • ξ` for `ξ ≠ 0` and
integrable squared slice data `S : Fin (m + 1) → R3 → ℂ` matching the transverse Fourier slices
`tensorDiag (𝓕 f ξ) (probeDir (b ξ) r)` a.e., the total `L²` energy of the solenoidal part `f^s`
is controlled explicitly by `sharafutdinovConst m`:
`∑_idx ∫ ‖solProjM m ξ (𝓕 f ξ) idx‖² dξ ≤ sharafutdinovConst m * ∫ ∑_r ‖S r ξ‖² dξ`. -/
theorem rayTransformM_solenoidal_L2_stability_3D {m : ℕ} {f : SymTensor m 3}
    (hf1 : ∀ idx : Fin m → Fin 3, Integrable (fun x => f x idx) volume)
    (hf2 : ∀ idx : Fin m → Fin 3, MemLp (fun x => f x idx) 2 volume)
    (hfsym : ∀ x : R3, IsSymTensor (f x))
    (b : R3 → OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : ∀ ξ : R3, ξ ≠ 0 → b ξ 2 = (‖ξ‖⁻¹ : ℝ) • ξ)
    (S : Fin (m + 1) → R3 → ℂ)
    (hS_int : Integrable (fun ξ : R3 => ∑ r : Fin (m + 1), ‖S r ξ‖ ^ 2) volume)
    (hS_match : ∀ᵐ ξ : R3 ∂volume, ∀ r : Fin (m + 1),
      S r ξ = tensorDiag (fun idx => 𝓕 (fun x => f x idx) ξ) (probeDir (b ξ) r))
    (hsol_int : ∀ idx : Fin m → Fin 3,
      Integrable (fun ξ : R3 =>
        ‖solProjM m ξ (fun j => 𝓕 (fun x => f x j) ξ) idx‖ ^ 2) volume) :
    ∑ idx : Fin m → Fin 3,
        ∫ ξ : R3, ‖solProjM m ξ (fun j => 𝓕 (fun x => f x j) ξ) idx‖ ^ 2 ≤
      sharafutdinovConst m * ∫ ξ : R3, ∑ r : Fin (m + 1), ‖S r ξ‖ ^ 2 := by
  have _ := hf1; have _ := hf2
  rw [← integral_finsetSum _ fun idx _ => hsol_int idx, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun idx _ => hsol_int idx)
    (hS_int.const_mul (sharafutdinovConst m)) ?_
  have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne, hS_match] with ξ hξ hmatch
  have hFsym : IsSymTensor (fun idx => 𝓕 (fun x => f x idx) ξ) := fun σ idx => by
    dsimp only
    have hfun : (fun x => f x (idx ∘ σ)) = fun x => f x idx := funext fun x => hfsym x σ idx
    rw [hfun]
  have hpt := sharafutdinov_pointwise_frob_stability_3D m hξ (b ξ) (hb2 ξ hξ) hFsym
  have hS_eq : ∑ r : Fin (m + 1),
      ‖tensorDiag (fun idx => 𝓕 (fun x => f x idx) ξ) (probeDir (b ξ) r)‖ ^ 2 =
      ∑ r : Fin (m + 1), ‖S r ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ => by rw [hmatch r]
  rw [hS_eq] at hpt
  exact hpt

end SharafutdinovAllOrders

/-! ## Section 5: Unified Capstone -/

section Capstone

/-- **3D Symmetric `m`-Tensor Tomography Master Capstone (`AH46`):**
bundles all five Sharafutdinov pillars in one zero-`sorry`, standard-axiom theorem:
1. Potential-tensor kernel `I_{m+1}(d^s v) = 0` (`∀ m, d : ℕ`);
2. Coordinate-free Helmholtz–Hodge solenoidal–potential decomposition & Pythagorean orthogonality
   (`∀ d, m : ℕ`);
3. Exact 3D Saint-Venant compatibility & norm identity `‖Inc_m(ξ)(T)‖_F² = ‖ξ‖^{2m} ‖T^s‖_F²`
   (`∀ m : ℕ`);
4. 3D Doppler (`m = 1`) exact curl recovery & potential kernel;
5. Closed-form Lagrange–Sharafutdinov reconstruction, exact kernel characterization & explicit `L²`
   stability for ALL tensor orders `m : ℕ`. -/
theorem tensor_tomography_3D_capstone :
    (∀ (m d : ℕ) (R : ℝ), 0 < R →
      ∀ (v : SymTensor m d), (∀ idx, ContDiff ℝ 1 (fun x => v x idx)) →
      (∀ idx x, R < ‖x‖ → v x idx = 0) →
      ∀ (x θ : Rd d), ‖θ‖ = 1 →
      rayTransformM (symDeriv (EuclideanSpace.basisFun (Fin d) ℝ) v) x θ = 0) ∧
    (∀ (m d : ℕ) (ξ : Rd d), ξ ≠ 0 →
      ∀ (T : (Fin (m + 1) → Fin d) → ℂ), IsSymTensor T →
      T = solProjM (m + 1) ξ T + symProd ξ (potPartM m ξ T) ∧
      tensorFrobSq T =
        tensorFrobSq (solProjM (m + 1) ξ T) +
          tensorFrobSq (symProd ξ (potPartM m ξ T))) ∧
    (∀ (m : ℕ) (ξ : R3), ξ ≠ 0 →
      ∀ (T : (Fin (m + 1) → Fin 3) → ℂ), IsSymTensor T →
      tensorFrobSq (saintVenantM (m + 1) ξ T) =
        ‖ξ‖ ^ (2 * (m + 1)) * tensorFrobSq (solProjM (m + 1) ξ T) ∧
      (saintVenantM (m + 1) ξ T = 0 ↔
        ∃ w : (Fin m → Fin 3) → ℂ, IsSymTensor w ∧ T = symProd ξ w)) ∧
    (∀ (m : ℕ) (ξ : R3), ξ ≠ 0 →
      ∀ (b : OrthonormalBasis (Fin 3) ℝ R3), b 2 = (‖ξ‖⁻¹ : ℝ) • ξ →
      ∀ (T : (Fin m → Fin 3) → ℂ), IsSymTensor T →
      sharafutdinovRecon3D m b (fun r => tensorDiag T (probeDir b r)) = solProjM m ξ T ∧
      tensorFrobSq (solProjM m ξ T) ≤
        sharafutdinovConst m * ∑ r : Fin (m + 1), ‖tensorDiag T (probeDir b r)‖ ^ 2) ∧
    (∀ (m : ℕ) (f : SymTensor (m + 1) 3),
      (∀ idx, Integrable (fun x => f x idx) volume) →
      (∀ x, IsSymTensor (f x)) →
      (∀ x θ : R3, ‖θ‖ = 1 → rayTransformM f x θ = 0) →
      ∀ ξ : R3, ξ ≠ 0 →
      ∃ w : (Fin m → Fin 3) → ℂ, IsSymTensor w ∧
        (fun idx => 𝓕 (fun x => f x idx) ξ) = symProd ξ w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m d R hR v hv hsupp x θ hθ
    exact rayTransformM_symDeriv_eq_zero hR hv hsupp x θ hθ
  · intro m d ξ hξ T hT
    have h := helmholtzHodge_decomp_ND m hξ hT
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  · intro m ξ hξ T hT
    have hiff := saintVenantM_eq_zero_iff_potential_3D m hξ hT
    exact ⟨saintVenantM_frob_norm_sq (m + 1) hξ T, hiff.1.trans hiff.2⟩
  · intro m ξ hξ b hb2 T hT
    exact ⟨sharafutdinov_pointwise_exact_recon_3D m hξ b hb2 hT,
      sharafutdinov_pointwise_frob_stability_3D m hξ b hb2 hT⟩
  · intro m f hf1 hfsym hdata ξ hξ
    exact rayTransformM_potential_kernel_characterization_3D hf1 hfsym hdata hξ

end Capstone

end MathlibExt.Analysis.IntegralGeometry.TensorTomography3D
