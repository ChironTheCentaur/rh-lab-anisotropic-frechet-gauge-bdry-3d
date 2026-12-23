/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
public import MathlibExt.Analysis.IntegralGeometry.TensorTomography3D

/-!
# Linearized 3D Anisotropic Calderón Problem & Tensor Tomography Equivalence (`AH62`)

Establishes the **exact algebraic, analytic, and inverse-tomographic equivalence** between the
linearized 3D anisotropic Calderón problem at the Euclidean background `A₀ = I₃` and
Sharafutdinov's 3D symmetric `2`-tensor X-ray tomography (`TensorTomography3D`, AH46):

1. **Section 1 — 3D Trace-Reversal Isomorphism & Gauge-to-Potential Equivalence:**
   - `tensorTrace3 T := ∑ k : Fin 3, T ![k, k]`,
   - `traceRev3 T idx := (if idx 0 = idx 1 then tensorTrace3 T else 0) - T idx`
     (`T ↦ tr(T) I₃ - T`),
   - `traceRev3Inv S idx := (if idx 0 = idx 1 then (2 : ℂ)⁻¹ * tensorTrace3 S else 0) - S idx`
     (`S ↦ ½ tr(S) I₃ - S`), proved mutual two-sided inverses preserving symmetry.
   - Exact Pythagorean Frobenius norm identity:
     `tensorFrobSq (traceRev3 H) = tensorFrobSq H + ‖tensorTrace3 H‖ ^ 2`, giving
     `tensorFrobSq H ≤ tensorFrobSq (traceRev3 H) ≤ 4 * tensorFrobSq H`.
   - **Exact spatial gauge bridge:** `traceRev3` maps the linearized diffeomorphism gauge tensor
     `anisoGaugeTensor (Dv + Dvᵀ - (div v) I₃)` identically to `-2 • symDeriv v` (the potential
     tensor kernel of the 2-tensor X-ray transform `I₂`).
   - **Exact Fourier gauge bridge:** `traceRev3 (fourierAnisoGauge ξ w) = (-2 : ℂ) • symProd ξ w`
     and `traceRev3Inv (symProd ξ w) = fourierAnisoGauge ξ (fun j => -(2 : ℂ)⁻¹ * w ![j])`.
2. **Section 2 — Harmonic CGO Plane-Wave Pairing = Trace-Reversed Tensor Fourier Slice:**
   - Explicit entire harmonic CGO pair `cgoHarmWave1 ξ η` and `cgoHarmWave2 ξ η` solving
     `Δ u₁ = Δ u₂ = 0` everywhere on `ℝ³` with `u₁(x) u₂(x) = exp(-2π i ⟪x, ξ⟫)`.
   - **Exact linearized DtN–to–tensor-tomography slice identity
     (`linCalderonPair_cgoHarm_eq_tensorDiag_fourier`):** for any integrable symmetric 2-tensor
     perturbation `H` supported in `Q_L`, any `ξ ≠ 0`, and any orthonormal frame `(θ, η, ‖ξ‖⁻¹ ξ)`:
     $$\Lambda'_{I_3}(H)[u_1, u_2]
       = -\pi^2 \|\xi\|^2\,
         \langle \mathcal{F}(\mathrm{traceRev3}\,H)(\xi),\, \theta^{\otimes 2}\rangle.$$
   - Direct X-ray integral corollary (`linCalderonPair_cgoHarm_eq_fourier_rayTransform`):
     identifies `\Lambda'_{I_3}(H)[u_1, u_2]` directly with the 2D Fourier transform of
     `rayTransformM (traceRev3 H) (·, θ)`.
3. **Section 3 — Exact Kernel Characterization (`ker Λ'_{I₃} = {Dv + Dvᵀ - (div v)I}`),
   Closed-Form Solenoidal Reconstruction & Explicit Stability:**
   - `linearized_aniso_calderon_exact_recon_3D`: closed-form Lagrange–Sharafutdinov formula
     recovering `solProjM 2 ξ (𝓕 (traceRev3 H) ξ)` from 3 explicit harmonic CGO probe pairings!
   - `linearized_aniso_calderon_kernel_characterization_3D`: complete two-way characterization of
     `ker Λ'_{I₃}` — every boundary-vanishing `anisoGaugeTensor` lies in `ker Λ'_{I₃}` (via
     `aniso_linearized_gauge_kernel_ND`), and conversely every integrable symmetric
     `H ∈ ker Λ'_{I₃}` has `solProjM 2 ξ (𝓕 (traceRev3 H) ξ) = 0`,
     `saintVenantM 2 ξ (𝓕 (traceRev3 H) ξ) = 0`, and `(𝓕 H ξ) = fourierAnisoGauge ξ w` at EVERY
     nonzero frequency `ξ ∈ ℝ³`!
   - `linearized_aniso_calderon_solenoidal_uniqueness_3D`: if `traceRev3 H` is `L²` and solenoidal,
     then `H ∈ ker Λ'_{I₃} ⟹ H =ᵐ[volume] 0`.
   - `linearized_aniso_calderon_pointwise_stability_3D`: explicit pointwise Frobenius stability
     with constant `sharafutdinovConst 2 / (π⁴ ‖ξ‖⁴)`.
4. **Section 4 — Unified Capstone (`linearized_aniso_calderon_tensor_tomography_3D_capstone`).**
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Real Complex Matrix
open scoped BigOperators FourierTransform InnerProductSpace ENNReal ComplexConjugate Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
open MathlibExt.Analysis.IntegralGeometry.TensorTomography3D

namespace MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

/-- Standard orthonormal basis on `ℝ³`. -/
abbrev stdBasis3D : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-! ## Section 1: 3D Trace-Reversal Isomorphism & Gauge-to-Potential Equivalence -/

section TraceReversalAlgebra

/-- Trace of a 3D `2`-tensor `T : (Fin 2 → Fin 3) → ℂ`: `tr(T) = ∑_{k=0}^2 T(k, k)`. -/
def tensorTrace3 (T : (Fin 2 → Fin 3) → ℂ) : ℂ :=
  ∑ k : Fin 3, T ![k, k]

/-- 3D trace-reversal linear map `T ↦ tr(T) I₃ - T` on `2`-tensors. -/
def traceRev3 (T : (Fin 2 → Fin 3) → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (if idx 0 = idx 1 then tensorTrace3 T else 0) - T idx

/-- Inverse of `traceRev3` in 3D: `S ↦ (1/2) tr(S) I₃ - S`. -/
def traceRev3Inv (S : (Fin 2 → Fin 3) → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (if idx 0 = idx 1 then (2 : ℂ)⁻¹ * tensorTrace3 S else 0) - S idx

/-- Fourier-space linearized anisotropic diffeomorphism gauge symbol at wavevector `ξ ∈ ℝ³`:
`(G_ξ w)_{ij} = ξ_i w_j + ξ_j w_i - δ_{ij} ∑_k ξ_k w_k`. -/
def fourierAnisoGauge (ξ : R3) (w : Fin 3 → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (ξ (idx 0) : ℂ) * w (idx 1) + (ξ (idx 1) : ℂ) * w (idx 0) -
    if idx 0 = idx 1 then ∑ k : Fin 3, (ξ k : ℂ) * w k else 0

/-- Spatial linearized diffeomorphism gauge `2`-tensor `Dv + Dvᵀ - (div v) I₃` packaged as a
`SymTensor 2 3`. -/
def anisoGaugeSym2 (v : Fin 3 → R3 → ℂ) : SymTensor 2 3 :=
  fun x idx => anisoGaugeTensor stdBasis3D v x (idx 0) (idx 1)

private lemma fin2_eta (idx : Fin 2 → Fin 3) : idx = ![idx 0, idx 1] := by
  ext k; fin_cases k <;> rfl

lemma tensorTrace3_traceRev3 (T : (Fin 2 → Fin 3) → ℂ) :
    tensorTrace3 (traceRev3 T) = 2 * tensorTrace3 T := by
  unfold tensorTrace3 traceRev3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold tensorTrace3
  ring

lemma tensorTrace3_traceRev3Inv (S : (Fin 2 → Fin 3) → ℂ) :
    tensorTrace3 (traceRev3Inv S) = (2 : ℂ)⁻¹ * tensorTrace3 S := by
  unfold tensorTrace3 traceRev3Inv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold tensorTrace3
  ring

/-- `traceRev3Inv` is a left inverse of `traceRev3` on all 3D `2`-tensors. -/
theorem traceRev3Inv_traceRev3 (T : (Fin 2 → Fin 3) → ℂ) :
    traceRev3Inv (traceRev3 T) = T := by
  ext idx
  unfold traceRev3Inv
  rw [tensorTrace3_traceRev3]
  unfold traceRev3
  split_ifs <;> ring

/-- `traceRev3Inv` is a right inverse of `traceRev3` on all 3D `2`-tensors. -/
theorem traceRev3_traceRev3Inv (S : (Fin 2 → Fin 3) → ℂ) :
    traceRev3 (traceRev3Inv S) = S := by
  ext idx
  unfold traceRev3
  rw [tensorTrace3_traceRev3Inv]
  unfold traceRev3Inv
  split_ifs <;> ring

lemma isSymTensor_iff_swap {T : (Fin 2 → Fin 3) → ℂ} :
    IsSymTensor T ↔ ∀ i j : Fin 3, T ![j, i] = T ![i, j] := by
  constructor
  · intro h i j
    have hsw := h (Equiv.swap (0 : Fin 2) 1) ![i, j]
    have hcomp : (![i, j] ∘ (Equiv.swap (0 : Fin 2) 1)) = ![j, i] := by
      ext k; fin_cases k <;> rfl
    rwa [hcomp] at hsw
  · intro h σ idx
    have hcases : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
      by_cases h0 : σ 0 = 0
      · left
        ext k
        fin_cases k
        · exact congrArg Fin.val h0
        · have hne : σ 1 ≠ 0 :=
            fun h1 => absurd (σ.injective (h1.trans h0.symm)) (by decide)
          have hlt := (σ 1).isLt
          have hne' : (σ 1).val ≠ 0 := fun hz => hne (Fin.ext hz)
          change (σ 1).val = 1
          omega
      · right
        have h01 : σ 0 = 1 := by
          ext; have hlt := (σ 0).isLt
          have hne' : (σ 0).val ≠ 0 := fun hz => h0 (Fin.ext hz)
          change (σ 0).val = 1; omega
        have h10 : σ 1 = 0 := by
          by_contra h1
          have h11 : σ 1 = 1 := by
            ext; have hlt := (σ 1).isLt
            have hne' : (σ 1).val ≠ 0 := fun hz => h1 (Fin.ext hz)
            change (σ 1).val = 1; omega
          exact absurd (σ.injective (h01.trans h11.symm)) (by decide)
        ext k; fin_cases k <;> simp [h01, h10]
    rcases hcases with rfl | rfl
    · rfl
    · have h1 : idx = ![idx 0, idx 1] := fin2_eta idx
      have h2 : idx ∘ Equiv.swap (0 : Fin 2) 1 = ![idx 1, idx 0] := by
        ext k; fin_cases k <;> rfl
      rw [h2, h (idx 0) (idx 1), ← h1]

lemma isSymTensor_traceRev3 {T : (Fin 2 → Fin 3) → ℂ} (hT : IsSymTensor T) :
    IsSymTensor (traceRev3 T) := by
  rw [isSymTensor_iff_swap] at hT ⊢
  intro i j
  simp [traceRev3, hT i j, eq_comm]

lemma isSymTensor_traceRev3Inv {S : (Fin 2 → Fin 3) → ℂ} (hS : IsSymTensor S) :
    IsSymTensor (traceRev3Inv S) := by
  rw [isSymTensor_iff_swap] at hS ⊢
  intro i j
  simp [traceRev3Inv, hS i j, eq_comm]

lemma isSymTensor_fourierAnisoGauge (ξ : R3) (w : Fin 3 → ℂ) :
    IsSymTensor (fourierAnisoGauge ξ w) := by
  rw [isSymTensor_iff_swap]
  intro i j
  unfold fourierAnisoGauge
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  ring

/-- **Exact 3D Trace-Reversal Frobenius Identity:**
`‖traceRev3 H‖_F² = ‖H‖_F² + |tr(H)|²` for every 3D `2`-tensor `H`. -/
theorem tensorFrobSq_traceRev3 (H : (Fin 2 → Fin 3) → ℂ) :
    tensorFrobSq (traceRev3 H) = tensorFrobSq H + ‖tensorTrace3 H‖ ^ 2 := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun idx => (idx 0, idx 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun idx => (fin2_eta idx).symm
      right_inv := fun ⟨i, j⟩ => rfl }
  have hsum : ∀ T : (Fin 2 → Fin 3) → ℂ,
      tensorFrobSq T = ∑ i : Fin 3, ∑ j : Fin 3, ‖T ![i, j]‖ ^ 2 := fun T => by
    unfold tensorFrobSq
    rw [Fintype.sum_equiv e (fun idx => ‖T idx‖ ^ 2) (fun p => ‖T ![p.1, p.2]‖ ^ 2)
      (fun idx => by dsimp [e]; rw [← fin2_eta idx]), Fintype.sum_prod_type]
  rw [hsum, hsum]
  set τ : ℂ := tensorTrace3 H
  have hnorm_sub : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * conj b).re := fun a b => by
    have h1 : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * conj (a - b) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * conj a := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h3 : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * conj b := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexp : (a - b) * conj (a - b) =
        a * conj a + b * conj b - (a * conj b + conj (a * conj b)) := by
      simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hre := congrArg Complex.re (h1.trans hexp)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, ← h2, ← h3,
      Complex.conj_re] at hre
    linarith
  have hsplit : ∀ i j : Fin 3,
      ‖traceRev3 H ![i, j]‖ ^ 2 =
        ‖H ![i, j]‖ ^ 2 + (if i = j then ‖τ‖ ^ 2 - 2 * (τ * conj (H ![i, i])).re else 0) := by
    intro i j
    unfold traceRev3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [hnorm_sub τ (H ![i, i])]
      ring
    · simp only [hij, ↓reduceIte, zero_sub, norm_neg, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hre_sum : ∑ i : Fin 3, 2 * (τ * conj (H ![i, i])).re = 2 * ‖τ‖ ^ 2 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, ← map_sum]
    have htr : ∑ i : Fin 3, H ![i, i] = τ := rfl
    rw [htr, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre_sum]
  ring

/-- Sharp two-sided Frobenius equivalence `‖H‖_F² ≤ ‖traceRev3 H‖_F² ≤ 4 ‖H‖_F²`. -/
theorem tensorFrobSq_traceRev3_bounds (H : (Fin 2 → Fin 3) → ℂ) :
    tensorFrobSq H ≤ tensorFrobSq (traceRev3 H) ∧
      tensorFrobSq (traceRev3 H) ≤ 4 * tensorFrobSq H := by
  rw [tensorFrobSq_traceRev3]
  refine ⟨by linarith [sq_nonneg ‖tensorTrace3 H‖], ?_⟩
  have htr_le : ‖tensorTrace3 H‖ ^ 2 ≤ 3 * tensorFrobSq H := by
    unfold tensorTrace3
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun _ => (1 : ℝ)) (fun k => ‖H ![k, k]‖)
    have h1 : ‖∑ k : Fin 3, H ![k, k]‖ ^ 2 ≤ 3 * ∑ k : Fin 3, ‖H ![k, k]‖ ^ 2 := by
      calc ‖∑ k : Fin 3, H ![k, k]‖ ^ 2
          ≤ (∑ k : Fin 3, ‖H ![k, k]‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ k : Fin 3, (1 : ℝ) * ‖H ![k, k]‖) ^ 2 := by simp
        _ ≤ (∑ _ : Fin 3, (1 : ℝ) ^ 2) * ∑ k : Fin 3, ‖H ![k, k]‖ ^ 2 := hcs
        _ = 3 * ∑ k : Fin 3, ‖H ![k, k]‖ ^ 2 := by norm_num
    have hdiag : ∑ k : Fin 3, ‖H ![k, k]‖ ^ 2 ≤ tensorFrobSq H := by
      unfold tensorFrobSq
      let s : Finset (Fin 2 → Fin 3) := Finset.univ.image (fun k : Fin 3 => ![k, k])
      have hinj : Set.InjOn (fun k : Fin 3 => ![k, k]) (Finset.univ : Finset (Fin 3)) := by
        intro a _ b _ hab
        exact congrFun hab 0
      rw [← Finset.sum_image (f := fun idx => ‖H idx‖ ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    linarith
  linarith

/-- **Exact Spatial Gauge-to-Potential Equivalence:**
`traceRev3` sends the linearized diffeomorphism gauge tensor `Dv + Dvᵀ - (div v) I₃` identically
to `-2 • d^s v` (the potential-tensor kernel of the 3D symmetric `2`-tensor X-ray transform). -/
theorem traceRev3_anisoGaugeSym2_eq (v : Fin 3 → R3 → ℂ) (x : R3) :
    traceRev3 (anisoGaugeSym2 v x) =
      (-2 : ℂ) • symDeriv stdBasis3D (fun y (i : Fin 1 → Fin 3) => v (i 0) y) x := by
  ext idx
  have htr : tensorTrace3 (anisoGaugeSym2 v x) = -(∑ k : Fin 3, dirDeriv stdBasis3D k (v k) x) := by
    unfold tensorTrace3 anisoGaugeSym2 anisoGaugeTensor
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold traceRev3
  rw [htr]
  simp only [Pi.smul_apply, smul_eq_mul, anisoGaugeSym2, anisoGaugeTensor, symDeriv,
    Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Function.comp_apply]
  have h0 : idx ((0 : Fin 2).succAbove 0) = idx 1 := rfl
  have h1 : idx ((Fin.succ (0 : Fin 1)).succAbove 0) = idx 0 := rfl
  have h00 : idx (Fin.succ (0 : Fin 1)) = idx 1 := rfl
  simp only [h0, h1, h00]
  have hinv : (-2 : ℂ) * ((1 : ℂ) + 1)⁻¹ = -1 := by norm_num
  split_ifs <;> (push_cast; rw [← mul_assoc, hinv]; ring)

/-- **Exact Fourier Gauge-to-Potential Equivalence (`traceRev3`):**
`traceRev3 (fourierAnisoGauge ξ w) = -2 • (ξ ⊙ w)`. -/
theorem traceRev3_fourierAnisoGauge_eq (ξ : R3) (w : Fin 3 → ℂ) :
    traceRev3 (fourierAnisoGauge ξ w) =
      (-2 : ℂ) • symProd ξ (fun i : Fin 1 → Fin 3 => w (i 0)) := by
  ext idx
  have htr : tensorTrace3 (fourierAnisoGauge ξ w) = -(∑ k : Fin 3, (ξ k : ℂ) * w k) := by
    unfold tensorTrace3 fourierAnisoGauge
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold traceRev3
  rw [htr]
  simp only [Pi.smul_apply, smul_eq_mul, fourierAnisoGauge, symProd,
    Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Function.comp_apply]
  have h0 : idx ((0 : Fin 2).succAbove 0) = idx 1 := rfl
  have h1 : idx ((Fin.succ (0 : Fin 1)).succAbove 0) = idx 0 := rfl
  have h00 : idx (Fin.succ (0 : Fin 1)) = idx 1 := rfl
  simp only [h0, h1, h00]
  have hinv : (-2 : ℂ) * ((1 : ℂ) + 1)⁻¹ = -1 := by norm_num
  split_ifs <;> (push_cast; rw [← mul_assoc, hinv]; ring)

/-- **Inverse Fourier Potential-to-Gauge Recovery:**
any symmetric Fourier potential tensor `ξ ⊙ w` pulls back under `traceRev3Inv` to an exact
anisotropic Calderón diffeomorphism gauge tensor `fourierAnisoGauge ξ (-(1/2) w)`. -/
theorem traceRev3Inv_symProd_eq (ξ : R3) (w : (Fin 1 → Fin 3) → ℂ) :
    traceRev3Inv (symProd ξ w) = fourierAnisoGauge ξ (fun j => -(2 : ℂ)⁻¹ * w ![j]) := by
  have h1 : symProd ξ w =
      (-2 : ℂ) • symProd ξ (fun i : Fin 1 → Fin 3 => -(2 : ℂ)⁻¹ * w ![i 0]) := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, symProd, Fin.sum_univ_succ, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    have h0 : (idx ∘ (0 : Fin 2).succAbove) = ![idx 1] := by ext k; fin_cases k; rfl
    have h1' : (idx ∘ (Fin.succ (0 : Fin 1)).succAbove) = ![idx 0] := by ext k; fin_cases k; rfl
    rw [h0, h1']
    simp only [Matrix.cons_val_zero]
    ring
  rw [h1, ← traceRev3_fourierAnisoGauge_eq ξ (fun j => -(2 : ℂ)⁻¹ * w ![j]),
    traceRev3Inv_traceRev3]

/-- Fourier transform commutes pointwise with `traceRev3` on integrable 3D `2`-tensor fields. -/
theorem fourier_traceRev3_eq {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume) (ξ : R3) :
    (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) =
      traceRev3 (fun idx => 𝓕 (fun x => H x idx) ξ) := by
  ext idx
  unfold traceRev3
  have htr_int : Integrable (fun x => tensorTrace3 (H x)) volume := by
    unfold tensorTrace3; exact integrable_finsetSum _ fun k _ => hH1 ![k, k]
  have hite_int : Integrable (fun x => if idx 0 = idx 1 then tensorTrace3 (H x) else 0) volume := by
    by_cases h : idx 0 = idx 1
    · simpa [h] using htr_int
    · simp [h]
  dsimp only
  rw [Real.fourier_eq, Real.fourier_eq]
  have hsub : (fun x => Real.fourierChar (-⟪x, ξ⟫_ℝ) •
      ((if idx 0 = idx 1 then tensorTrace3 (H x) else 0) - H x idx)) =
      fun x => Real.fourierChar (-⟪x, ξ⟫_ℝ) • (if idx 0 = idx 1 then tensorTrace3 (H x) else 0) -
        Real.fourierChar (-⟪x, ξ⟫_ℝ) • H x idx := funext fun x => smul_sub _ _ _
  rw [hsub]
  have hint1 : Integrable (fun x => Real.fourierChar (-⟪x, ξ⟫_ℝ) •
      (if idx 0 = idx 1 then tensorTrace3 (H x) else 0)) volume := by
    have hcont : Continuous (fun x : R3 => (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) :=
      (continuous_subtype_val.comp Real.continuous_fourierChar).comp
        (continuous_neg.comp (continuous_id.inner continuous_const))
    refine hite_int.norm.mono' (hcont.aestronglyMeasurable.mul hite_int.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hint2 : Integrable (fun x => Real.fourierChar (-⟪x, ξ⟫_ℝ) • H x idx) volume := by
    have hcont : Continuous (fun x : R3 => (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) :=
      (continuous_subtype_val.comp Real.continuous_fourierChar).comp
        (continuous_neg.comp (continuous_id.inner continuous_const))
    refine (hH1 idx).norm.mono' (hcont.aestronglyMeasurable.mul (hH1 idx).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  rw [integral_sub hint1 hint2]
  congr 1
  by_cases h : idx 0 = idx 1
  · simp only [h, ↓reduceIte, tensorTrace3]
    have hfun : (fun x => Real.fourierChar (-⟪x, ξ⟫_ℝ) • ∑ k : Fin 3, H x ![k, k]) =
        fun x => ∑ k : Fin 3, Real.fourierChar (-⟪x, ξ⟫_ℝ) • H x ![k, k] :=
      funext fun x => Finset.smul_sum
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.fourier_eq]
    · intro k _
      have hcont : Continuous (fun x : R3 => (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp
          (continuous_neg.comp (continuous_id.inner continuous_const))
      refine (hH1 ![k, k]).norm.mono'
        (hcont.aestronglyMeasurable.mul (hH1 ![k, k]).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  · simp [h]

end TraceReversalAlgebra

/-! ## Section 2: Harmonic CGO Pairing = Trace-Reversed Tensor Fourier Slice -/

section HarmonicCGOSlice

/-- Linearized 3D anisotropic Calderón DtN bilinear pairing at the Euclidean background `A₀ = I₃`:
$$\Lambda'_{I_3}(H)[u_1, u_2]
  = \int_{Q_L} \sum_{i, j = 0}^2 H(x)_{ij}\,(\partial_i u_1)(x)\,(\partial_j u_2)(x)\,dx.$$ -/
def linCalderonPair (L : ℝ) (H : SymTensor 2 3) (u₁ u₂ : R3 → ℂ) : ℂ :=
  ∫ x in boxSetND stdBasis3D L,
    ∑ i : Fin 3, ∑ j : Fin 3,
      H x ![i, j] * dirDeriv stdBasis3D i u₁ x * dirDeriv stdBasis3D j u₂ x

/-- First harmonic Calderón CGO wavevector scaled for the `2π` Fourier convention:
`ζ₁(ξ, η) = π ξ + i π ‖ξ‖ η`. -/
def cgoHarmVec1 (ξ η : R3) : ComplexVec 3 :=
  ⟨Real.pi • ξ, (Real.pi * ‖ξ‖) • η⟩

/-- Second harmonic Calderón CGO wavevector scaled for the `2π` Fourier convention:
`ζ₂(ξ, η) = π ξ - i π ‖ξ‖ η`. -/
def cgoHarmVec2 (ξ η : R3) : ComplexVec 3 :=
  ⟨Real.pi • ξ, (-(Real.pi * ‖ξ‖)) • η⟩

/-- First entire harmonic CGO plane wave `u₁(x) = exp(-i ⟨ζ₁, x⟩)`. -/
def cgoHarmWave1 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I * evalRND (cgoHarmVec1 ξ η) x)

/-- Second entire harmonic CGO plane wave `u₂(x) = exp(-i ⟨ζ₂, x⟩)`. -/
def cgoHarmWave2 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I * evalRND (cgoHarmVec2 ξ η) x)

lemma cdotND_cgoHarmVec_null {ξ η : R3} (hη : ‖η‖ = 1) (horth : ⟪ξ, η⟫_ℝ = 0) :
    cdotND (cgoHarmVec1 ξ η) (cgoHarmVec1 ξ η) = 0 ∧
      cdotND (cgoHarmVec2 ξ η) (cgoHarmVec2 ξ η) = 0 := by
  have horth' : ⟪η, ξ⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
  constructor <;>
  · simp only [cdotND, cgoHarmVec1, cgoHarmVec2, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hη, horth, horth', one_pow, mul_one,
      mul_zero]
    push_cast; ring

lemma contDiff_cgoHarmWave (ζ : ComplexVec 3) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : R3 => Complex.exp (-Complex.I * evalRND ζ x)) := by
  have hre : ContDiff ℝ n (fun y : R3 => (⟪ζ.re, y⟫_ℝ : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp ((innerSL ℝ ζ.re).contDiff.of_le le_top)
  have him : ContDiff ℝ n (fun y : R3 => (⟪ζ.im, y⟫_ℝ : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp ((innerSL ℝ ζ.im).contDiff.of_le le_top)
  exact (Complex.contDiff_exp.of_le le_top).comp
    (contDiff_const.mul (hre.add (contDiff_const.mul him)))

/-- Both `cgoHarmWave1 ξ η` and `cgoHarmWave2 ξ η` are `C^∞` entire harmonic functions on `ℝ³`
(`∑_i ∂_i² u = 0`) whenever `‖η‖ = 1` and `⟪ξ, η⟫ = 0`. -/
theorem cgoHarmWave_smooth_and_harmonic {ξ η : R3} (hη : ‖η‖ = 1) (horth : ⟪ξ, η⟫_ℝ = 0) :
    ContDiff ℝ 3 (cgoHarmWave1 ξ η) ∧ ContDiff ℝ 3 (cgoHarmWave2 ξ η) ∧
    (∀ x : R3, ∑ i : Fin 3,
      dirDeriv stdBasis3D i (dirDeriv stdBasis3D i (cgoHarmWave1 ξ η)) x = 0) ∧
    (∀ x : R3, ∑ i : Fin 3,
      dirDeriv stdBasis3D i (dirDeriv stdBasis3D i (cgoHarmWave2 ξ η)) x = 0) := by
  obtain ⟨hn1, hn2⟩ := cdotND_cgoHarmVec_null hη horth
  have hlap : ∀ ζ : ComplexVec 3, cdotND ζ ζ = 0 → ∀ x : R3,
      ∑ i : Fin 3, dirDeriv stdBasis3D i
        (dirDeriv stdBasis3D i (fun y => Complex.exp (-Complex.I * evalRND ζ y))) x = 0 := by
    intro ζ hnull x
    have hdiff : Differentiable ℝ (fun y : R3 => Complex.exp (-Complex.I * evalRND ζ y)) :=
      (contDiff_cgoHarmWave ζ 1).differentiable one_ne_zero
    have hd : ∀ i : Fin 3,
        dirDeriv stdBasis3D i
          (dirDeriv stdBasis3D i (fun y => Complex.exp (-Complex.I * evalRND ζ y))) x =
        -(evalRND ζ (stdBasis3D i) * evalRND ζ (stdBasis3D i)) *
          Complex.exp (-Complex.I * evalRND ζ x) := fun i => by
      have h1 : dirDeriv stdBasis3D i (fun y => Complex.exp (-Complex.I * evalRND ζ y)) =
          fun y => (-Complex.I * evalRND ζ (stdBasis3D i)) *
            Complex.exp (-Complex.I * evalRND ζ y) :=
        funext fun y => dirDeriv_cgoExpNeg stdBasis3D i ζ y
      rw [h1]
      have h2 : dirDeriv stdBasis3D i (fun y => (-Complex.I * evalRND ζ (stdBasis3D i)) *
          Complex.exp (-Complex.I * evalRND ζ y)) x =
          (-Complex.I * evalRND ζ (stdBasis3D i)) *
            dirDeriv stdBasis3D i (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x := by
        unfold dirDeriv
        rw [fderiv_const_mul (hdiff x)]
        rfl
      rw [h2, dirDeriv_cgoExpNeg]
      ring_nf; simp [Complex.I_sq]
    simp_rw [hd, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_evalRND_mul_eq_cdotND, hnull,
      neg_zero, zero_mul]
  exact ⟨contDiff_cgoHarmWave _ 3, contDiff_cgoHarmWave _ 3, hlap _ hn1, hlap _ hn2⟩

lemma cgoHarmWave_mul_eq_fourierChar (ξ η x : R3) :
    cgoHarmWave1 ξ η x * cgoHarmWave2 ξ η x = (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) := by
  unfold cgoHarmWave1 cgoHarmWave2
  rw [← Complex.exp_add, Real.fourierChar_apply]
  congr 1
  unfold evalRND cgoHarmVec1 cgoHarmVec2
  simp only [inner_smul_left, RCLike.conj_to_real, real_inner_comm ξ x]
  push_cast; ring

/-- Orthogonal resolution of the identity for an orthonormal basis `c` on `ℝ³`. -/
lemma orthonormal_basis_resolution_3D (c : OrthonormalBasis (Fin 3) ℝ R3) (i j : Fin 3) :
    ∑ a : Fin 3, c a i * c a j = if i = j then 1 else 0 := by
  have h1 : ∑ a : Fin 3, ⟪stdBasis3D i, c a⟫_ℝ * ⟪c a, stdBasis3D j⟫_ℝ =
      ⟪stdBasis3D i, stdBasis3D j⟫_ℝ :=
    c.sum_inner_mul_inner (stdBasis3D i) (stdBasis3D j)
  have hci : ∀ a : Fin 3, ⟪stdBasis3D i, c a⟫_ℝ = c a i := fun a => by
    simp [stdBasis3D, EuclideanSpace.inner_single_left]
  have hcj : ∀ a : Fin 3, ⟪c a, stdBasis3D j⟫_ℝ = c a j := fun a => by
    rw [real_inner_comm]; simp [stdBasis3D, EuclideanSpace.inner_single_left]
  simp_rw [hci, hcj] at h1
  rw [h1]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, stdBasis3D.orthonormal.1 i, one_pow]
  · simp only [hij, ↓reduceIte]
    exact stdBasis3D.orthonormal.2 hij

/-- **Exact Pointwise Algebraic Slice Identity:**
for any symmetric 3D `2`-tensor `T`, any nonzero `ξ`, and any orthonormal basis `c` with
`c 2 = ‖ξ‖⁻¹ • ξ`, contracting `T` with `(-i ζ₁) ⊗ (-i ζ₂)` (for `η = c 1`, `θ = c 0`) equals
`-π² ‖ξ‖² · tensorDiag (traceRev3 T) θ`! -/
theorem pointwise_cgoHarm_contraction_eq_traceRev3 {T : (Fin 2 → Fin 3) → ℂ} (hT : IsSymTensor T)
    {ξ : R3} (hξ : ξ ≠ 0) (c : OrthonormalBasis (Fin 3) ℝ R3)
    (hc2 : c 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      T ![i, j] * (-Complex.I * evalRND (cgoHarmVec1 ξ (c 1)) (stdBasis3D i)) *
        (-Complex.I * evalRND (cgoHarmVec2 ξ (c 1)) (stdBasis3D j)) =
    -((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * tensorDiag (traceRev3 T) (c 0) := by
  have hsym : ∀ i j : Fin 3, T ![j, i] = T ![i, j] := isSymTensor_iff_swap.mp hT
  have hξ_eq : ∀ i : Fin 3, ξ i = ‖ξ‖ * c 2 i := fun i => by
    have h := congrFun (congrArg WithLp.ofLp hc2) i
    simp only [PiLp.smul_apply, smul_eq_mul] at h
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    rw [h]; field_simp [hn]
  have hev1 : ∀ i : Fin 3,
      evalRND (cgoHarmVec1 ξ (c 1)) (stdBasis3D i) =
        (Real.pi : ℂ) * (‖ξ‖ : ℂ) * ((c 2 i : ℂ) + Complex.I * (c 1 i : ℂ)) := fun i => by
    unfold evalRND cgoHarmVec1
    simp only [inner_smul_left, RCLike.conj_to_real]
    have h1 : ⟪ξ, stdBasis3D i⟫_ℝ = ξ i := by
      rw [real_inner_comm]; simp [stdBasis3D, EuclideanSpace.inner_single_left]
    have h2 : ⟪c 1, stdBasis3D i⟫_ℝ = c 1 i := by
      rw [real_inner_comm]; simp [stdBasis3D, EuclideanSpace.inner_single_left]
    rw [h1, h2, hξ_eq i]; push_cast; ring
  have hev2 : ∀ j : Fin 3,
      evalRND (cgoHarmVec2 ξ (c 1)) (stdBasis3D j) =
        (Real.pi : ℂ) * (‖ξ‖ : ℂ) * ((c 2 j : ℂ) - Complex.I * (c 1 j : ℂ)) := fun j => by
    unfold evalRND cgoHarmVec2
    simp only [inner_smul_left, RCLike.conj_to_real]
    have h1 : ⟪ξ, stdBasis3D j⟫_ℝ = ξ j := by
      rw [real_inner_comm]; simp [stdBasis3D, EuclideanSpace.inner_single_left]
    have h2 : ⟪c 1, stdBasis3D j⟫_ℝ = c 1 j := by
      rw [real_inner_comm]; simp [stdBasis3D, EuclideanSpace.inner_single_left]
    rw [h1, h2, hξ_eq j]; push_cast; ring
  have hterm : ∀ i j : Fin 3,
      T ![i, j] * (-Complex.I * evalRND (cgoHarmVec1 ξ (c 1)) (stdBasis3D i)) *
        (-Complex.I * evalRND (cgoHarmVec2 ξ (c 1)) (stdBasis3D j)) =
      -((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (T ![i, j] * ((c 2 i : ℂ) * (c 2 j : ℂ) + (c 1 i : ℂ) * (c 1 j : ℂ)) +
          Complex.I * (T ![i, j] * ((c 1 i : ℂ) * (c 2 j : ℂ) - (c 2 i : ℂ) * (c 1 j : ℂ)))) := by
    intro i j
    rw [hev1 i, hev2 j]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  -- Antisymmetric imaginary cross term vanishes identically by symmetry of `T`:
  have hcross : ∑ i : Fin 3, ∑ j : Fin 3,
      T ![i, j] * ((c 1 i : ℂ) * (c 2 j : ℂ) - (c 2 i : ℂ) * (c 1 j : ℂ)) = 0 := by
    have hsplit : ∑ i : Fin 3, ∑ j : Fin 3,
        T ![i, j] * ((c 1 i : ℂ) * (c 2 j : ℂ) - (c 2 i : ℂ) * (c 1 j : ℂ)) =
        (∑ i : Fin 3, ∑ j : Fin 3, T ![i, j] * (c 1 i : ℂ) * (c 2 j : ℂ)) -
          ∑ i : Fin 3, ∑ j : Fin 3, T ![i, j] * (c 2 i : ℂ) * (c 1 j : ℂ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [hsplit]
    have hswap : ∑ i : Fin 3, ∑ j : Fin 3, T ![i, j] * (c 2 i : ℂ) * (c 1 j : ℂ) =
        ∑ i : Fin 3, ∑ j : Fin 3, T ![i, j] * (c 1 i : ℂ) * (c 2 j : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    rw [hswap, sub_self]
  rw [show (∑ i : Fin 3, ∑ j : Fin 3,
      Complex.I * (T ![i, j] * ((c 1 i : ℂ) * (c 2 j : ℂ) - (c 2 i : ℂ) * (c 1 j : ℂ)))) = 0 by
    simp_rw [← Finset.mul_sum]; rw [hcross, mul_zero], add_zero]
  congr 1
  -- Resolution of the identity: `c 2 i * c 2 j + c 1 i * c 1 j = δ_{ij} - c 0 i * c 0 j`!
  have hres : ∀ i j : Fin 3,
      (c 2 i : ℂ) * (c 2 j : ℂ) + (c 1 i : ℂ) * (c 1 j : ℂ) =
        (if i = j then (1 : ℂ) else 0) - (c 0 i : ℂ) * (c 0 j : ℂ) := fun i j => by
    have hR := orthonormal_basis_resolution_3D c i j
    rw [Fin.sum_univ_three] at hR
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at hR ⊢
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
      push_cast at hC
      linear_combination hC
    · simp only [hij, ↓reduceIte] at hR ⊢
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
      push_cast at hC
      linear_combination hC
  simp_rw [hres, mul_sub, Finset.sum_sub_distrib]
  have htr_sum : ∑ i : Fin 3, ∑ j : Fin 3, T ![i, j] * (if i = j then (1 : ℂ) else 0) =
      tensorTrace3 T := by
    unfold tensorTrace3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite]
  rw [htr_sum]
  -- Match `tensorDiag (traceRev3 T) (c 0)`!
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun idx => (idx 0, idx 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun idx => (fin2_eta idx).symm
      right_inv := fun ⟨i, j⟩ => rfl }
  unfold tensorDiag
  rw [Fintype.sum_equiv e _ (fun p => traceRev3 T ![p.1, p.2] * ((c 0 p.1 : ℂ) * (c 0 p.2 : ℂ)))
    (fun idx => by
      dsimp [e]; rw [← fin2_eta idx, Fin.prod_univ_two]), Fintype.sum_prod_type]
  have htr_apply : ∀ i j : Fin 3,
      traceRev3 T ![i, j] * ((c 0 i : ℂ) * (c 0 j : ℂ)) =
        (if i = j then tensorTrace3 T else 0) * ((c 0 i : ℂ) * (c 0 j : ℂ)) -
          T ![i, j] * ((c 0 i : ℂ) * (c 0 j : ℂ)) := fun i j => by
    unfold traceRev3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_mul]
    rfl
  simp_rw [htr_apply, Finset.sum_sub_distrib]
  congr 1
  have hnorm0 : ∑ i : Fin 3, (c 0 i : ℂ) * (c 0 i : ℂ) = 1 := by
    have hR : ∑ i : Fin 3, c 0 i * c 0 i = 1 := by
      have h := real_inner_self_eq_norm_sq (c 0)
      rw [c.orthonormal.1 0, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct] using h
    exact_mod_cast hR
  have hdiag : ∑ i : Fin 3, ∑ j : Fin 3,
      (if i = j then tensorTrace3 T else 0) * ((c 0 i : ℂ) * (c 0 j : ℂ)) =
      tensorTrace3 T * ∑ i : Fin 3, (c 0 i : ℂ) * (c 0 i : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  rw [hdiag, hnorm0, mul_one]

/-- **Exact Linearized Anisotropic Calderón–to–Tensor-Tomography Fourier-Slice Identity:**
for any integrable symmetric `2`-tensor perturbation `H` supported inside `Q_L`, any nonzero
wavevector `ξ ∈ ℝ³`, and any orthonormal basis `c` with `c 2 = ‖ξ‖⁻¹ • ξ`, the linearized DtN
pairing of the entire harmonic CGO pair `(cgoHarmWave1 ξ (c 1), cgoHarmWave2 ξ (c 1))` equals
`-π² ‖ξ‖²` times the Fourier slice `tensorDiag (𝓕 (traceRev3 H) ξ) (c 0)`! -/
theorem linCalderonPair_cgoHarm_eq_tensorDiag_fourier {L : ℝ} {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0)
    {ξ : R3} (hξ : ξ ≠ 0) (c : OrthonormalBasis (Fin 3) ℝ R3)
    (hc2 : c 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    linCalderonPair L H (cgoHarmWave1 ξ (c 1)) (cgoHarmWave2 ξ (c 1)) =
      -((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
        tensorDiag (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) (c 0) := by
  unfold linCalderonPair
  have hpt : ∀ x : R3,
      ∑ i : Fin 3, ∑ j : Fin 3,
          H x ![i, j] * dirDeriv stdBasis3D i (cgoHarmWave1 ξ (c 1)) x *
            dirDeriv stdBasis3D j (cgoHarmWave2 ξ (c 1)) x =
        -((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (tensorDiag (traceRev3 (H x)) (c 0) * (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) := fun x => by
    have hd1 : ∀ i : Fin 3, dirDeriv stdBasis3D i (cgoHarmWave1 ξ (c 1)) x =
        (-Complex.I * evalRND (cgoHarmVec1 ξ (c 1)) (stdBasis3D i)) * cgoHarmWave1 ξ (c 1) x :=
      fun i => dirDeriv_cgoExpNeg stdBasis3D i (cgoHarmVec1 ξ (c 1)) x
    have hd2 : ∀ j : Fin 3, dirDeriv stdBasis3D j (cgoHarmWave2 ξ (c 1)) x =
        (-Complex.I * evalRND (cgoHarmVec2 ξ (c 1)) (stdBasis3D j)) * cgoHarmWave2 ξ (c 1) x :=
      fun j => dirDeriv_cgoExpNeg stdBasis3D j (cgoHarmVec2 ξ (c 1)) x
    simp_rw [hd1, hd2]
    have hfac : ∑ i : Fin 3, ∑ j : Fin 3,
        H x ![i, j] * ((-Complex.I * evalRND (cgoHarmVec1 ξ (c 1)) (stdBasis3D i)) *
          cgoHarmWave1 ξ (c 1) x) *
          ((-Complex.I * evalRND (cgoHarmVec2 ξ (c 1)) (stdBasis3D j)) *
            cgoHarmWave2 ξ (c 1) x) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          H x ![i, j] * (-Complex.I * evalRND (cgoHarmVec1 ξ (c 1)) (stdBasis3D i)) *
            (-Complex.I * evalRND (cgoHarmVec2 ξ (c 1)) (stdBasis3D j))) *
          (cgoHarmWave1 ξ (c 1) x * cgoHarmWave2 ξ (c 1) x) := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, pointwise_cgoHarm_contraction_eq_traceRev3 (hHsym x) hξ c hc2,
      cgoHarmWave_mul_eq_fourierChar]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  -- Extend integral from `Q_L` to all of `ℝ³` using `hHsupp`:
  have hzero_out : ∀ x : R3, x ∉ boxSetND stdBasis3D L →
      tensorDiag (traceRev3 (H x)) (c 0) * (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) = 0 := by
    intro x hx
    have htr0 : traceRev3 (H x) = 0 := by
      ext idx; unfold traceRev3 tensorTrace3
      simp [hHsupp x hx]
    rw [htr0]; unfold tensorDiag; simp
  have hext :
      ∫ x in boxSetND stdBasis3D L,
          tensorDiag (traceRev3 (H x)) (c 0) * (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) =
        ∫ x : R3,
          tensorDiag (traceRev3 (H x)) (c 0) * (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) := by
    rw [← integral_indicator (measurableSet_boxSetND stdBasis3D L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND stdBasis3D L
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_out x hx]
  rw [hext]
  unfold tensorDiag
  have htr_int : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => traceRev3 (H x) idx) volume := by
    intro idx
    unfold traceRev3
    have htr_all : Integrable (fun x => tensorTrace3 (H x)) volume := by
      unfold tensorTrace3; exact integrable_finsetSum _ fun k _ => hH1 ![k, k]
    have h1 : Integrable (fun x => if idx 0 = idx 1 then tensorTrace3 (H x) else 0) volume := by
      by_cases h : idx 0 = idx 1
      · simpa [h] using htr_all
      · simp [h]
    exact h1.sub (hH1 idx)
  have hphase_c : Continuous (fun x : R3 => (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).comp
      (continuous_neg.comp (continuous_id.inner continuous_const))
  have hterm_int : ∀ idx : Fin 2 → Fin 3,
      Integrable (fun x => traceRev3 (H x) idx * (∏ k : Fin 2, (c 0 (idx k) : ℂ)) *
        (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) volume := fun idx => by
    refine ((htr_int idx).mul_const (∏ k : Fin 2, (c 0 (idx k) : ℂ))).norm.mono'
      (((htr_int idx).aestronglyMeasurable.mul aestronglyMeasurable_const).mul
        hphase_c.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Circle.norm_coe, mul_one]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun idx _ => hterm_int idx]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Real.fourier_eq]
  have hreord : (fun x => traceRev3 (H x) idx * (∏ k : Fin 2, (c 0 (idx k) : ℂ)) *
      (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) =
      fun x => (Real.fourierChar (-⟪x, ξ⟫_ℝ) • traceRev3 (H x) idx) *
        (∏ k : Fin 2, (c 0 (idx k) : ℂ)) := funext fun x => by
    rw [Circle.smul_def, smul_eq_mul]; ring
  rw [hreord, integral_mul_const]

/-- Cyclic index permutation sending `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` (so `(c.reindex rotPerm3) 2 = c 0`). -/
def rotPerm3 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- **Direct X-Ray Integral Equivalence:**
identifies the linearized anisotropic Calderón pairing `linCalderonPair L H u₁ u₂` directly with
`-π² ‖ξ‖²` times the 2D transverse Fourier transform of the `2`-tensor X-ray transform
`rayTransformM (traceRev3 H)` along direction `c 0`! -/
theorem linCalderonPair_cgoHarm_eq_fourier_rayTransform {L : ℝ} {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0)
    {ξ : R3} (hξ : ξ ≠ 0) (c : OrthonormalBasis (Fin 3) ℝ R3)
    (hc2 : c 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    let cRot : OrthonormalBasis (Fin 3) ℝ R3 := c.reindex rotPerm3
    linCalderonPair L H (cgoHarmWave1 ξ (c 1)) (cgoHarmWave2 ξ (c 1)) =
      -((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ∫ y : Fin 2 → ℝ,
          (Real.fourierChar (-⟪y 0 • cRot 0 + y 1 • cRot 1, ξ⟫_ℝ) : ℂ) *
            rayTransformM (fun x => traceRev3 (H x)) (y 0 • cRot 0 + y 1 • cRot 1) (c 0) := by
  intro cRot
  have htr_int : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => traceRev3 (H x) idx) volume := by
    intro idx; unfold traceRev3
    have htr_all : Integrable (fun x => tensorTrace3 (H x)) volume := by
      unfold tensorTrace3; exact integrable_finsetSum _ fun k _ => hH1 ![k, k]
    have h1 : Integrable (fun x => if idx 0 = idx 1 then tensorTrace3 (H x) else 0) volume := by
      by_cases h : idx 0 = idx 1
      · simpa [h] using htr_all
      · simp [h]
    exact h1.sub (hH1 idx)
  have hcRot2 : cRot 2 = c 0 := by
    simp [cRot, rotPerm3]
  have horth : ⟪ξ, cRot 2⟫_ℝ = 0 := by
    rw [hcRot2, show ξ = ‖ξ‖ • c 2 by
      rw [hc2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
      inner_smul_left, c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
  have hslice := fourier_rayTransformM_eq_3D (f := fun x => traceRev3 (H x)) htr_int cRot horth
  rw [hcRot2] at hslice
  rw [linCalderonPair_cgoHarm_eq_tensorDiag_fourier hH1 hHsym hHsupp hξ c hc2, ← hslice]

end HarmonicCGOSlice

/-! ## Section 3: Closed-Form Solenoidal Reconstruction, Exact Kernel & Explicit Stability -/

section ReconstructionKernelAndStability

/-- Explicit orthogonal partner to `probeDir b r` in the plane `span(b 0, b 1)`:
`probeOrthDir b r = (1 / √(1 + r²)) • (-r b 0 + b 1)`. -/
def probeOrthDir (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) : R3 :=
  (1 / Real.sqrt (1 + (r : ℝ) ^ 2)) • (-(r : ℝ) • b 0 + b 1)

lemma norm_probeOrthDir (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    ‖probeOrthDir b r‖ = 1 := by
  unfold probeOrthDir
  have hpos : 0 < 1 + (r : ℝ) ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hpos))]
  have hsq : ‖-(r : ℝ) • b 0 + b 1‖ ^ 2 = 1 + (r : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      b.orthonormal.1 0, b.orthonormal.1 1,
      b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    simp; ring
  have hnorm : ‖-(r : ℝ) • b 0 + b 1‖ = Real.sqrt (1 + (r : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hnorm, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

lemma inner_probeDir_probeOrthDir (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    ⟪probeDir b r, probeOrthDir b r⟫_ℝ = 0 := by
  unfold probeDir probeOrthDir
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    b.orthonormal.1 0, b.orthonormal.1 1,
    b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
    b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
  simp

lemma inner_probeOrthDir_b2 (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    ⟪b 2, probeOrthDir b r⟫_ℝ = 0 := by
  unfold probeOrthDir
  rw [inner_smul_right, inner_add_right, inner_smul_right,
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  simp

/-- Explicit 3D orthonormal probe frame `(probeDir b r, probeOrthDir b r, b 2)` for each
Sharafutdinov probe index `r : Fin 3`. -/
def probeFrame3D (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    OrthonormalBasis (Fin 3) ℝ R3 :=
  let v : Fin 3 → R3 := ![probeDir b r, probeOrthDir b r, b 2]
  have horth : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact norm_probeDir b r
      · exact norm_probeOrthDir b r
      · exact b.orthonormal.1 2
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact inner_probeDir_probeOrthDir b r
      · rw [real_inner_comm]; exact inner_probeDir_b2 b r
      · rw [real_inner_comm]; exact inner_probeDir_probeOrthDir b r
      · exact absurd rfl hij
      · rw [real_inner_comm]; exact inner_probeOrthDir_b2 b r
      · exact inner_probeDir_b2 b r
      · exact inner_probeOrthDir_b2 b r
      · exact absurd rfl hij
  OrthonormalBasis.mk horth (by
    have hli := horth.linearIndependent
    have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
    have hsp := (basisOfLinearIndependentOfCardEqFinrank hli hcard.symm).span_eq
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
    exact hsp.ge)

lemma probeFrame3D_apply_0 (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    probeFrame3D b r 0 = probeDir b r := by
  simp [probeFrame3D]

lemma probeFrame3D_apply_1 (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    probeFrame3D b r 1 = probeOrthDir b r := by
  simp [probeFrame3D]

lemma probeFrame3D_apply_2 (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    probeFrame3D b r 2 = b 2 := by
  simp [probeFrame3D]

/-- **Closed-Form Solenoidal Reconstruction in Linearized 3D Anisotropic Calderón:**
for every nonzero frequency `ξ ∈ ℝ³`, every orthonormal frame `b` with `b 2 = ‖ξ‖⁻¹ • ξ`, and
every integrable symmetric `2`-tensor perturbation `H` supported in `Q_L`, the solenoidal part
`solProjM 2 ξ (𝓕 (traceRev3 H) ξ)` is recovered **identically in closed form** from the `3`
explicit harmonic CGO linearized DtN pairings
`linCalderonPair L H (cgoHarmWave1 ξ (probeOrthDir b r)) (cgoHarmWave2 ξ (probeOrthDir b r))`! -/
theorem linearized_aniso_calderon_exact_recon_3D {L : ℝ} {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0)
    {ξ : R3} (hξ : ξ ≠ 0) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    sharafutdinovRecon3D 2 b
        (fun r : Fin 3 =>
          (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
            linCalderonPair L H
              (cgoHarmWave1 ξ (probeOrthDir b r))
              (cgoHarmWave2 ξ (probeOrthDir b r))) =
      solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) := by
  have hFsym : IsSymTensor (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) := fun σ idx => by
    dsimp only
    have hfun : (fun x => traceRev3 (H x) (idx ∘ σ)) = fun x => traceRev3 (H x) idx :=
      funext fun x => isSymTensor_traceRev3 (hHsym x) σ idx
    rw [hfun]
  have hden_ne : -(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hpi) hn)
  have hvals : (fun r : Fin 3 =>
      (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
        linCalderonPair L H
          (cgoHarmWave1 ξ (probeOrthDir b r))
          (cgoHarmWave2 ξ (probeOrthDir b r))) =
      fun r : Fin 3 =>
        tensorDiag (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) (probeDir b r) := by
    funext r
    have hslice := linCalderonPair_cgoHarm_eq_tensorDiag_fourier hH1 hHsym hHsupp hξ
      (probeFrame3D b r) (by rw [probeFrame3D_apply_2, hb2])
    rw [probeFrame3D_apply_0, probeFrame3D_apply_1] at hslice
    rw [hslice]
    have hmul : -((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
        -(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by ring
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  rw [hvals]
  exact sharafutdinov_pointwise_exact_recon_3D 2 hξ b hb2 hFsym

/-- **Explicit Pointwise Solenoidal Stability in Linearized 3D Anisotropic Calderón:**
for every `ξ ≠ 0` and frame `b` with `b 2 = ‖ξ‖⁻¹ • ξ`, the squared Frobenius norm of the
solenoidal part of `𝓕 (traceRev3 H) ξ` is explicitly controlled by
`sharafutdinovConst 2 / (π⁴ ‖ξ‖⁴)` times the sum of squared harmonic CGO linearized DtN pairings! -/
theorem linearized_aniso_calderon_pointwise_stability_3D {L : ℝ} {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0)
    {ξ : R3} (hξ : ξ ≠ 0) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    tensorFrobSq (solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ)) ≤
      (sharafutdinovConst 2 / (Real.pi ^ 4 * ‖ξ‖ ^ 4)) *
        ∑ r : Fin 3,
          ‖linCalderonPair L H
            (cgoHarmWave1 ξ (probeOrthDir b r))
            (cgoHarmWave2 ξ (probeOrthDir b r))‖ ^ 2 := by
  have hFsym : IsSymTensor (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) := fun σ idx => by
    dsimp only
    have hfun : (fun x => traceRev3 (H x) (idx ∘ σ)) = fun x => traceRev3 (H x) idx :=
      funext fun x => isSymTensor_traceRev3 (hHsym x) σ idx
    rw [hfun]
  have hstab := sharafutdinov_pointwise_frob_stability_3D 2 hξ b hb2 hFsym
  have hpi4 : 0 < Real.pi ^ 4 * ‖ξ‖ ^ 4 :=
    mul_pos (pow_pos Real.pi_pos 4) (pow_pos (norm_pos_iff.mpr hξ) 4)
  have hterm : ∀ r : Fin 3,
      ‖tensorDiag (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) (probeDir b r)‖ ^ 2 =
        ‖linCalderonPair L H
          (cgoHarmWave1 ξ (probeOrthDir b r))
          (cgoHarmWave2 ξ (probeOrthDir b r))‖ ^ 2 / (Real.pi ^ 4 * ‖ξ‖ ^ 4) := fun r => by
    have hslice := linCalderonPair_cgoHarm_eq_tensorDiag_fourier hH1 hHsym hHsupp hξ
      (probeFrame3D b r) (by rw [probeFrame3D_apply_2, hb2])
    rw [probeFrame3D_apply_0, probeFrame3D_apply_1] at hslice
    rw [hslice, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (sq_nonneg ‖ξ‖), mul_pow, mul_pow]
    have h1 : (Real.pi ^ 2) ^ 2 * (‖ξ‖ ^ 2) ^ 2 = Real.pi ^ 4 * ‖ξ‖ ^ 4 := by ring
    rw [h1]
    field_simp [hpi4.ne']
  simp_rw [hterm, ← Finset.sum_div] at hstab
  calc tensorFrobSq (solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ))
      ≤ sharafutdinovConst 2 *
          ((∑ r : Fin 3, ‖linCalderonPair L H (cgoHarmWave1 ξ (probeOrthDir b r))
            (cgoHarmWave2 ξ (probeOrthDir b r))‖ ^ 2) / (Real.pi ^ 4 * ‖ξ‖ ^ 4)) := hstab
    _ = (sharafutdinovConst 2 / (Real.pi ^ 4 * ‖ξ‖ ^ 4)) *
          ∑ r : Fin 3, ‖linCalderonPair L H (cgoHarmWave1 ξ (probeOrthDir b r))
            (cgoHarmWave2 ξ (probeOrthDir b r))‖ ^ 2 := by ring

/-- **Exact Kernel Characterization of the Linearized 3D Anisotropic Calderón Problem
(`ker Λ'_{I₃} = {Dv + Dvᵀ - (div v) I₃}`):**
1. **Forward (Gauge Kernel):** Every `C²` vector field `v` vanishing on `∂Q_L` produces
   `anisoGaugeSym2 v` satisfying `linCalderonPair L (anisoGaugeSym2 v) u₁ u₂ = 0` for all `C³`
   harmonic functions `u₁, u₂` on `Q_L`.
2. **Converse (Exact Completeness of the Gauge Kernel):** If an integrable symmetric `2`-tensor
   perturbation `H` supported in `Q_L` satisfies `linCalderonPair L H u₁ u₂ = 0` for all `C³`
   harmonic `u₁, u₂` on `Q_L`, then at EVERY nonzero frequency `ξ ∈ ℝ³`:
   - `solProjM 2 ξ (𝓕 (traceRev3 H) ξ) = 0`,
   - `saintVenantM 2 ξ (𝓕 (traceRev3 H) ξ) = 0`, AND
   - there exists `w : Fin 3 → ℂ` such that `(fun idx => 𝓕 (fun x => H x idx) ξ) =
     fourierAnisoGauge ξ w`! -/
theorem linearized_aniso_calderon_kernel_characterization_3D {L : ℝ} (hL : 0 < L) :
    (∀ (v : Fin 3 → R3 → ℂ), (∀ i, ContDiff ℝ 2 (v i)) →
      (∀ (i j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        v i (boxPoint stdBasis3D j (L / 2) y) = 0 ∧
        v i (boxPoint stdBasis3D j (-L / 2) y) = 0) →
      ∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
      (∀ x ∈ boxSetND stdBasis3D L,
        ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₁) x = 0) →
      (∀ x ∈ boxSetND stdBasis3D L,
        ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₂) x = 0) →
      linCalderonPair L (anisoGaugeSym2 v) u₁ u₂ = 0) ∧
    (∀ (H : SymTensor 2 3),
      (∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume) →
      (∀ x : R3, IsSymTensor (H x)) →
      (∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0) →
      (∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
        (∀ x ∈ boxSetND stdBasis3D L,
          ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₁) x = 0) →
        (∀ x ∈ boxSetND stdBasis3D L,
          ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₂) x = 0) →
        linCalderonPair L H u₁ u₂ = 0) →
      ∀ ξ : R3, ξ ≠ 0 →
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 ∧
        saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 ∧
        ∃ w : Fin 3 → ℂ, (fun idx => 𝓕 (fun x => H x idx) ξ) = fourierAnisoGauge ξ w) := by
  constructor
  · intro v hv hv_bdry u₁ u₂ hu₁ hu₂ hh₁ hh₂
    exact aniso_linearized_gauge_kernel_ND stdBasis3D hL hv hv_bdry hu₁ hu₂ hh₁ hh₂
  · intro H hH1 hHsym hHsupp hker ξ hξ
    let u : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
    have hsing : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => u)) := by
      refine ⟨fun _ => by simpa using hu, fun i j hij => ?_⟩
      exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
    obtain ⟨b, hb2_raw⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ := hb2_raw 2 (Set.mem_singleton 2)
    have hpair0 : ∀ r : Fin 3,
        linCalderonPair L H
          (cgoHarmWave1 ξ (probeOrthDir b r))
          (cgoHarmWave2 ξ (probeOrthDir b r)) = 0 := fun r => by
      have horth_r : ⟪ξ, probeOrthDir b r⟫_ℝ = 0 := by
        rw [show ξ = ‖ξ‖ • b 2 by
          rw [hb2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul],
          inner_smul_left, inner_probeOrthDir_b2 b r, mul_zero]
      obtain ⟨hc1, hc2, hh1, hh2⟩ :=
        cgoHarmWave_smooth_and_harmonic (norm_probeOrthDir b r) horth_r
      exact hker _ _ hc1 hc2 (fun x _ => hh1 x) (fun x _ => hh2 x)
    have hsol0 : solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 := by
      rw [← linearized_aniso_calderon_exact_recon_3D hH1 hHsym hHsupp hξ b hb2]
      have hfn : (fun r : Fin 3 =>
          (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
            linCalderonPair L H
              (cgoHarmWave1 ξ (probeOrthDir b r))
              (cgoHarmWave2 ξ (probeOrthDir b r))) = 0 :=
        funext fun r => by rw [hpair0 r, mul_zero]; rfl
      rw [hfn]
      ext idx
      unfold sharafutdinovRecon3D sharafutdinovReconFrame tensorMap
      simp
    have hFtr_sym : IsSymTensor (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) := fun σ idx => by
      dsimp only
      have hfun : (fun x => traceRev3 (H x) (idx ∘ σ)) = fun x => traceRev3 (H x) idx :=
        funext fun x => isSymTensor_traceRev3 (hHsym x) σ idx
      rw [hfun]
    have hsv0 : saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 :=
      ((saintVenantM_eq_zero_iff_potential_3D 1 hξ hFtr_sym).1).mpr hsol0
    obtain ⟨w1, _, hw1⟩ := ((saintVenantM_eq_zero_iff_potential_3D 1 hξ hFtr_sym).2).mp hsol0
    have hgauge : (fun idx => 𝓕 (fun x => H x idx) ξ) =
        fourierAnisoGauge ξ (fun j => -(2 : ℂ)⁻¹ * w1 ![j]) := by
      have h1 := fourier_traceRev3_eq hH1 ξ
      rw [hw1] at h1
      have h2 := congrArg traceRev3Inv h1.symm
      rw [traceRev3Inv_traceRev3, traceRev3Inv_symProd_eq] at h2
      exact h2
    exact ⟨hsol0, hsv0, ⟨fun j => -(2 : ℂ)⁻¹ * w1 ![j], hgauge⟩⟩

/-- **Solenoidal Uniqueness for Linearized 3D Anisotropic Calderón:**
if an `L¹ ∩ L²` symmetric `2`-tensor perturbation `H` supported in `Q_L` lies in `ker Λ'_{I₃}` and
its trace-reversal `traceRev3 H` is solenoidal
(`solProjM 2 ξ (𝓕 (traceRev3 H) ξ) = 𝓕 (traceRev3 H) ξ` for all `ξ ≠ 0`),
then `H =ᵐ[volume] 0`! -/
theorem linearized_aniso_calderon_solenoidal_uniqueness_3D {L : ℝ} (hL : 0 < L)
    {H : SymTensor 2 3}
    (hH1 : ∀ idx : Fin 2 → Fin 3, Integrable (fun x => H x idx) volume)
    (hH2 : ∀ idx : Fin 2 → Fin 3, MemLp (fun x => H x idx) 2 volume)
    (hHsym : ∀ x : R3, IsSymTensor (H x))
    (hHsupp : ∀ x : R3, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0)
    (hker : ∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
      (∀ x ∈ boxSetND stdBasis3D L,
        ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₁) x = 0) →
      (∀ x ∈ boxSetND stdBasis3D L,
        ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₂) x = 0) →
      linCalderonPair L H u₁ u₂ = 0)
    (hsol : ∀ ξ : R3, ξ ≠ 0 →
      solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) =
        fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) :
    ∀ idx : Fin 2 → Fin 3, (fun x => H x idx) =ᵐ[volume] 0 := by
  have hsol0 := (linearized_aniso_calderon_kernel_characterization_3D hL).2 H hH1 hHsym hHsupp hker
  have hFH0 : ∀ idx : Fin 2 → Fin 3, (fun ξ : R3 => 𝓕 (fun x => H x idx) ξ) =ᵐ[volume] 0 := by
    intro idx
    have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with ξ hξ
    have hFtr0 : (fun j => 𝓕 (fun x => traceRev3 (H x) j) ξ) = 0 :=
      (hsol ξ hξ).symm.trans (hsol0 ξ hξ).1
    have hinv := congrArg traceRev3Inv (fourier_traceRev3_eq hH1 ξ)
    rw [hFtr0, traceRev3Inv_traceRev3] at hinv
    have htr0 : traceRev3Inv (0 : (Fin 2 → Fin 3) → ℂ) = 0 := by
      ext j; unfold traceRev3Inv tensorTrace3; simp
    rw [htr0] at hinv
    exact congrFun hinv.symm idx
  intro idx
  have hnorm0 : ∫ x : R3, ‖H x idx‖ ^ 2 = 0 := by
    rw [← integral_norm_sq_fourier_eq (hH1 idx) (hH2 idx)]
    have hcongr : (fun ξ : R3 => ‖𝓕 (fun x => H x idx) ξ‖ ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hFH0 idx] with ξ hξ
      simp [hξ]
    simp [integral_congr_ae hcongr]
  have hint_sq : Integrable (fun x : R3 => ‖H x idx‖ ^ 2) volume :=
    (hH2 idx).norm.integrable_sq
  have hae_sq : (fun x : R3 => ‖H x idx‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hnorm0
  filter_upwards [hae_sq] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

end ReconstructionKernelAndStability

/-! ## Section 4: Unified Capstone -/

section Capstone

/-- **AH62 Master Capstone — Linearized 3D Anisotropic Calderón ↔ 3D Tensor Tomography:**
bundles:
1. Exact 3D trace-reversal bijection `traceRev3Inv ∘ traceRev3 = id`, Frobenius norm identity
   `‖traceRev3 H‖_F² = ‖H‖_F² + |tr(H)|²`, and gauge-to-potential equivalence
   `traceRev3 (Dv + Dvᵀ - (div v) I₃) = -2 d^s v`;
2. Exact harmonic CGO–to–Sharafutdinov Fourier-slice identity & closed-form solenoidal
   reconstruction from 3 explicit harmonic CGO pairings;
3. Exact two-way kernel characterization `ker Λ'_{I₃} = {Dv + Dvᵀ - (div v) I₃}` (Fourier gauge
   completeness) and solenoidal `L²` uniqueness;
4. Explicit pointwise Frobenius stability with constant `sharafutdinovConst 2 / (π⁴ ‖ξ‖⁴)`. -/
theorem linearized_aniso_calderon_tensor_tomography_3D_capstone :
    (∀ H : (Fin 2 → Fin 3) → ℂ,
      traceRev3Inv (traceRev3 H) = H ∧
      tensorFrobSq (traceRev3 H) = tensorFrobSq H + ‖tensorTrace3 H‖ ^ 2) ∧
    (∀ (v : Fin 3 → R3 → ℂ) (x : R3),
      traceRev3 (anisoGaugeSym2 v x) =
        (-2 : ℂ) • symDeriv stdBasis3D (fun y (i : Fin 1 → Fin 3) => v (i 0) y) x) ∧
    (∀ (L : ℝ), 0 < L →
      ∀ (H : SymTensor 2 3),
        (∀ idx, Integrable (fun x => H x idx) volume) →
        (∀ x, IsSymTensor (H x)) →
        (∀ x, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0) →
        ∀ (ξ : R3), ξ ≠ 0 → ∀ (b : OrthonormalBasis (Fin 3) ℝ R3),
          b 2 = (‖ξ‖⁻¹ : ℝ) • ξ →
          sharafutdinovRecon3D 2 b
              (fun r : Fin 3 =>
                (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
                  linCalderonPair L H
                    (cgoHarmWave1 ξ (probeOrthDir b r))
                    (cgoHarmWave2 ξ (probeOrthDir b r))) =
            solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) ∧
          tensorFrobSq (solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ)) ≤
            (sharafutdinovConst 2 / (Real.pi ^ 4 * ‖ξ‖ ^ 4)) *
              ∑ r : Fin 3,
                ‖linCalderonPair L H
                  (cgoHarmWave1 ξ (probeOrthDir b r))
                  (cgoHarmWave2 ξ (probeOrthDir b r))‖ ^ 2) ∧
    (∀ (L : ℝ), 0 < L →
      ∀ (H : SymTensor 2 3),
        (∀ idx, Integrable (fun x => H x idx) volume) →
        (∀ x, IsSymTensor (H x)) →
        (∀ x, x ∉ boxSetND stdBasis3D L → ∀ idx, H x idx = 0) →
        (∀ (u₁ u₂ : R3 → ℂ), ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
          (∀ x ∈ boxSetND stdBasis3D L,
            ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₁) x = 0) →
          (∀ x ∈ boxSetND stdBasis3D L,
            ∑ i : Fin 3, dirDeriv stdBasis3D i (dirDeriv stdBasis3D i u₂) x = 0) →
          linCalderonPair L H u₁ u₂ = 0) →
        ∀ ξ : R3, ξ ≠ 0 →
          solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 ∧
          saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (H x) idx) ξ) = 0 ∧
          ∃ w : Fin 3 → ℂ, (fun idx => 𝓕 (fun x => H x idx) ξ) = fourierAnisoGauge ξ w) :=
  ⟨fun H => ⟨traceRev3Inv_traceRev3 H, tensorFrobSq_traceRev3 H⟩,
   traceRev3_anisoGaugeSym2_eq,
   fun _ _ _ hH1 hHsym hHsupp _ hξ b hb2 =>
     ⟨linearized_aniso_calderon_exact_recon_3D hH1 hHsym hHsupp hξ b hb2,
      linearized_aniso_calderon_pointwise_stability_3D hH1 hHsym hHsupp hξ b hb2⟩,
   fun _ hL => (linearized_aniso_calderon_kernel_characterization_3D hL).2⟩

end Capstone

end MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D
