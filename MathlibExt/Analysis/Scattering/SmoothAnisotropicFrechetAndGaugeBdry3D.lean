/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
public import MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

/-!
# Derivative of the 3D anisotropic DtN map and gauge-free boundary recovery (`AH69`)

This file works with the weak `H¹(Q_L)` Dirichlet-to-Neumann pairing of the cube
`Q_L = (-L/2, L/2]³` for real symmetric uniformly elliptic matrix conductivities.

## Main results

* `abs_dtnPairing_taylor_le`, `hasDerivAt_dtnPairing`: for a bounded measurable uniformly elliptic
  background `A₀` and a bounded measurable symmetric perturbation `H`, the map
  `t ↦ ⟨Λ_{A₀ + t H} g, h⟩` has derivative `∫ ∇u_g · H ∇u_h` at `0`, with an explicit quadratic
  remainder bound.
* `hasDerivAt_dtnPairingC_one_harmonic`: at `A₀ = I₃` and on harmonic data this derivative is the
  linearized Calderón pairing.
* `nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1`,
  `nonlinear_aniso_dtn_solenoidal_uniqueness_3D_H1`, `nonlinear_aniso_dtn_solenoidal_recon_3D_H1`:
  first-order agreement of the nonlinear DtN maps at the identity forces `H` to be an
  infinitesimal diffeomorphism gauge at every nonzero frequency, and the solenoidal part is
  recovered in closed form from `t`-derivatives of the nonlinear pairing.
* `exists_isBdryShear`: an explicit smooth diffeomorphism of the cube that fixes all six faces
  pointwise and has derivative `[[I₂, b], [0, 1]]` at a given point of the open bottom face.
* `gauge_free_aniso_bdry_cofactor_recon_3D_H1`: for every continuous uniformly elliptic `A`,
  Hölder continuous at a point `p₀` of the open bottom face, the DtN energies of explicit
  oscillating probes converge to a constant times the square root of the quadratic form of the
  boundary cofactor `A₂₂ A_T - A_{T2} A_{2T}` at `p₀`.
* `gauge_free_aniso_bdry_cofactor_determination_3D_H1` and its metric form: equal weak DtN maps
  give equal boundary cofactors at `p₀`, that is equal tangential blocks of `(det A) A⁻¹`.
* `gauge_orbit_bdry_value_nonuniqueness_3D_H1`: the full matrix `A p₀` is never determined.

## Method

The oscillating-probe asymptotics of `NonVacuousAnisotropicCalderon3D` need `A_{T2} = 0` at `p₀`.
The boundary shear above moves a general `A` to that situation without changing its weak DtN map,
by the pushforward invariance of `BoxSobolevH1DtN3D`, and the boundary cofactor is invariant under
the shear. No normal rescaling is used and `det A_T` is not normalized.

## Scope

* The boundary theorems recover one invariant at one point of the open bottom face. They do not
  recover normal derivatives of the conductivity, or anything in the interior.
* The derivative results are statements about directions `H` at a fixed background. They are not a
  local uniqueness theorem for the nonlinear problem.
* Global uniqueness up to diffeomorphism for general smooth anisotropic conductivities in
  dimension three is an open problem and is not addressed here.

## Attribution

That the DtN map determines the boundary metric is due to J. M. Lee and G. Uhlmann, *Determining
anisotropic real-analytic conductivities by boundary measurements*, Comm. Pure Appl. Math. 42
(1989). The solenoidal decomposition and its inversion follow V. A. Sharafutdinov, *Integral
Geometry of Tensor Fields*, VSP (1994), through the earlier file
`LinearizedAnisotropicCalderonTensorTomography3D`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix FourierTransform
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D

/-! ### Section 1: the weak DtN pairing along an affine path of conductivities -/

section Frechet

/-- Widening the ellipticity constants keeps measurable uniform ellipticity. -/
theorem isMeasurableAnisoElliptic_mono {L c C c' C' : ℝ} {A : AnisoMatR 3} (hc : c' ≤ c)
    (hC : C ≤ C') (hE : IsMeasurableAnisoElliptic L c C A) :
    IsMeasurableAnisoElliptic L c' C' A := by
  refine ⟨hE.1, ?_⟩
  filter_upwards [hE.2] with x hx
  refine ⟨hx.1, fun v => ?_⟩
  have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hc h0).trans (hx.2 v).1,
    (hx.2 v).2.trans (mul_le_mul_of_nonneg_right hC h0)⟩

/-- The weak Dirichlet lift does not depend on the ellipticity constants used to build it. -/
theorem weakAnisoDirichletLiftMeas_const_indep {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c C A)
    (hE' : IsMeasurableAnisoElliptic L c' C' A) (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc hE g = weakAnisoDirichletLiftMeas hL hc' hE' g :=
  weakAnisoDirichletLiftMeas_unique hL hc' hE'
    (weakAnisoDirichletLiftMeas_sub_mem hL hc hE g)
    (weakAnisoDirichletLiftMeas_harmonic hL hc hE g)

/-- The weak DtN pairing does not depend on the ellipticity constants used to build it. -/
theorem weakAnisoDtNPairingMeas_const_indep {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c C A)
    (hE' : IsMeasurableAnisoElliptic L c' C' A) (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc hE g h = weakAnisoDtNPairingMeas hL hc' hE' g h := by
  unfold weakAnisoDtNPairingMeas
  rw [weakAnisoDirichletLiftMeas_const_indep hL hc hc' hE hE' g]

open Classical in
/-- The weak `H¹(Q_L)` DtN pairing as a total function of the conductivity: the value of
`weakAnisoDtNPairingMeas` when `A` is measurable and uniformly elliptic for some constants, and
`0` otherwise. This makes `t ↦ Λ_{A₀ + t H}` a function on all of `ℝ`. -/
noncomputable def dtnPairing (L : ℝ) (A : AnisoMatR 3) (g h : H1Box3 L) : ℝ :=
  if H : ∃ p : ℝ × ℝ, 0 < L ∧ 0 < p.1 ∧ IsMeasurableAnisoElliptic L p.1 p.2 A then
    weakAnisoDtNPairingMeas H.choose_spec.1 H.choose_spec.2.1 H.choose_spec.2.2 g h
  else 0

theorem dtnPairing_eq {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c C A) (g h : H1Box3 L) :
    dtnPairing L A g h = weakAnisoDtNPairingMeas hL hc hE g h := by
  have H : ∃ p : ℝ × ℝ, 0 < L ∧ 0 < p.1 ∧ IsMeasurableAnisoElliptic L p.1 p.2 A :=
    ⟨(c, C), hL, hc, hE⟩
  unfold dtnPairing
  rw [dite_eq_left H]
  exact weakAnisoDtNPairingMeas_const_indep _ _ _ _ _ g h

/-- An essentially bounded symmetric measurable matrix perturbation on `Q_L`. -/
def IsBddSymmPert (L M : ℝ) (H : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => H x i j) (μBox3 L)) ∧
  ∀ᵐ x ∂(μBox3 L), (H x).IsSymm ∧ ∀ i j : Fin 3, |H x i j| ≤ M

private lemma abs_quad_le_of_entry_bound {B : Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ}
    (hB : ∀ i j, |B i j| ≤ M) (v : Fin 3 → ℝ) :
    |dotProduct v (B.mulVec v)| ≤ 3 * M * ∑ i : Fin 3, v i ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0 0)
  have h1 : |dotProduct v (B.mulVec v)| ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * (|v i| * |v j|) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    calc |v i| * (|B i j| * |v j|) = |B i j| * (|v i| * |v j|) := by ring
      _ ≤ M * (|v i| * |v j|) := mul_le_mul_of_nonneg_right (hB i j) (by positivity)
  refine h1.trans ?_
  simp only [Fin.sum_univ_three]
  have h2 : (|v 0| + |v 1| + |v 2|) ^ 2 ≤ 3 * (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 0| - |v 2|)]
  simp only [sq_abs] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hM]

/-- **Openness of ellipticity along the path.** If `6 M |t| ≤ c_min`, then `A₀ + t H` is
measurable and uniformly elliptic with constants `c_min / 2` and `C_max + c_min / 2`. -/
theorem isMeasurableAnisoElliptic_add_smul {L c_min C_max M t : ℝ} {A₀ H : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A₀) (hH : IsBddSymmPert L M H)
    (ht : 6 * M * |t| ≤ c_min) :
    IsMeasurableAnisoElliptic L (c_min / 2) (C_max + c_min / 2) (fun x => A₀ x + t • H x) := by
  refine ⟨fun i j => ?_, ?_⟩
  · exact (hE.1 i j).add ((hH.1 i j).const_mul t)
  · filter_upwards [hE.2, hH.2] with x hx hxH
    refine ⟨hx.1.add (hxH.1.smul t), fun v => ?_⟩
    have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hq := abs_quad_le_of_entry_bound hxH.2 v
    have hsplit : dotProduct v ((A₀ x + t • H x).mulVec v) =
        dotProduct v ((A₀ x).mulVec v) + t * dotProduct v ((H x).mulVec v) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hbd : |t * dotProduct v ((H x).mulVec v)| ≤ c_min / 2 * ∑ i : Fin 3, v i ^ 2 := by
      rw [abs_mul]
      calc |t| * |dotProduct v ((H x).mulVec v)|
          ≤ |t| * (3 * M * ∑ i : Fin 3, v i ^ 2) := mul_le_mul_of_nonneg_left hq (abs_nonneg t)
        _ = (6 * M * |t|) / 2 * ∑ i : Fin 3, v i ^ 2 := by ring
        _ ≤ c_min / 2 * ∑ i : Fin 3, v i ^ 2 := by gcongr
    obtain ⟨h1, h2⟩ := abs_le.mp hbd
    obtain ⟨h3, h4⟩ := hx.2 v
    rw [hsplit]
    constructor <;> linarith

private lemma h1AnisoBilin_smul_mat {L : ℝ} (t : ℝ) (H : AnisoMatR 3) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => t • H x) u v = t * h1AnisoBilin L H u v := by
  unfold h1AnisoBilin
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Exact quadratic Taylor bound for the nonlinear weak DtN map.** For a measurable uniformly
elliptic `A₀`, an essentially bounded symmetric perturbation `H` with entries at most `M`, and
`6 M |t| ≤ c_min`, the pairing `⟨Λ_{A₀ + t H} g, h⟩` equals
`⟨Λ_{A₀} g, h⟩ + t ∫ ∇u_h · H ∇u_g` up to an explicit `O(t²)` error. -/
theorem abs_dtnPairing_taylor_le {L c_min C_max M t : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (ht : 6 * M * |t| ≤ c_min) (g h : H1Box3 L) :
    |dtnPairing L (fun x => A₀ x + t • H x) g h - dtnPairing L A₀ g h -
        t * h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
          (weakAnisoDirichletLiftMeas hL hc hE g)| ≤
      (9 * M ^ 2 * (c_min / 2)⁻¹ * ((C_max + c_min / 2) / (c_min / 2))) * t ^ 2 *
        ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by
  have hc2 : 0 < c_min / 2 := by positivity
  have hE0 : IsMeasurableAnisoElliptic L (c_min / 2) (C_max + c_min / 2) A₀ :=
    isMeasurableAnisoElliptic_mono (by linarith) (by linarith) hE
  have hEt := isMeasurableAnisoElliptic_add_smul hE hH ht
  have hCc : 0 ≤ (C_max + c_min / 2) / (c_min / 2) :=
    div_nonneg (hc2.le.trans (c_min_le_C_max_of_measurable hL hE0)) hc2.le
  rw [dtnPairing_eq hL hc2 hEt, dtnPairing_eq hL hc2 hE0,
    weakAnisoDirichletLiftMeas_const_indep hL hc hc2 hE hE0 h,
    weakAnisoDirichletLiftMeas_const_indep hL hc hc2 hE hE0 g,
    weak_aniso_alessandrini_H1_meas hL hc2 hEt hE0 g h]
  set κ := (C_max + c_min / 2) / (c_min / 2)
  set uh := weakAnisoDirichletLiftMeas hL hc2 hE0 h
  set ug := weakAnisoDirichletLiftMeas hL hc2 hE0 g
  set ut := weakAnisoDirichletLiftMeas hL hc2 hEt g
  have hδ : 0 ≤ M * |t| := by positivity
  have hbd : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3, |(A₀ x + t • H x) i j - A₀ x i j| ≤ M * |t| := by
    filter_upwards [hH.2] with x hx i j
    have : (A₀ x + t • H x) i j - A₀ x i j = t * H x i j := by
      simp [Matrix.add_apply, Matrix.smul_apply]
    rw [this, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.2 i j) (abs_nonneg t)
  have hD : ∀ w : H1Box3 L, h1AnisoBilin L (fun x => (A₀ x + t • H x) - A₀ x) uh w =
      ⟪h1GradLp L uh, mulAnisoLpMeas hL hc2 hEt (h1GradLp L w) -
        mulAnisoLpMeas hL hc2 hE0 (h1GradLp L w)⟫ := fun w => by
    rw [h1AnisoBilin_sub_mat_meas hL hc2 hEt hE0, h1AnisoBilin_eq_inner_meas hL hc2 hEt,
      h1AnisoBilin_eq_inner_meas hL hc2 hE0, inner_sub_right]
  have hlin : t * h1AnisoBilin L H uh ug =
      h1AnisoBilin L (fun x => (A₀ x + t • H x) - A₀ x) uh ug := by
    rw [← h1AnisoBilin_smul_mat]
    simp only [add_sub_cancel_left]
  have hkey : h1AnisoBilin L (fun x => (A₀ x + t • H x) - A₀ x) uh ut -
      t * h1AnisoBilin L H uh ug =
      ⟪h1GradLp L uh, mulAnisoLpMeas hL hc2 hEt (h1GradLp L (ut - ug)) -
        mulAnisoLpMeas hL hc2 hE0 (h1GradLp L (ut - ug))⟫ := by
    rw [hlin, hD, hD, ← inner_sub_right]
    congr 1
    simp only [map_sub]
    abel
  rw [hkey]
  have h1 : ‖h1GradLp L uh‖ ≤ Real.sqrt κ * ‖h1GradLp L h‖ :=
    (weakAnisoDirichletLiftMeas_grad_le hL hc2 hE0 h).2
  have h2 : ‖h1GradLp L (ut - ug)‖ ≤
      (c_min / 2)⁻¹ * (3 * (M * |t|) * (Real.sqrt κ * ‖h1GradLp L g‖)) := by
    refine (weakAnisoDirichletLiftMeas_grad_sub_le hL hc2 hEt hE0 g).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_sub_rev]
    refine (norm_mulAnisoLpMeas_sub_le_of_ae_entry_bound hL hc2 hδ hEt hE0 hbd _).trans ?_
    exact mul_le_mul_of_nonneg_left (weakAnisoDirichletLiftMeas_grad_le hL hc2 hEt g).2
      (by positivity)
  have h3 := norm_mulAnisoLpMeas_sub_le_of_ae_entry_bound hL hc2 hδ hEt hE0 hbd
    (h1GradLp L (ut - ug))
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖h1GradLp L uh‖ * ‖mulAnisoLpMeas hL hc2 hEt (h1GradLp L (ut - ug)) -
        mulAnisoLpMeas hL hc2 hE0 (h1GradLp L (ut - ug))‖
      ≤ (Real.sqrt κ * ‖h1GradLp L h‖) * (3 * (M * |t|) *
          ((c_min / 2)⁻¹ * (3 * (M * |t|) * (Real.sqrt κ * ‖h1GradLp L g‖)))) :=
        mul_le_mul h1 (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = (9 * M ^ 2 * (c_min / 2)⁻¹ * (Real.sqrt κ * Real.sqrt κ)) * |t| ^ 2 *
          ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hCc, sq_abs]

/-- **Differentiability of the nonlinear weak DtN map in the conductivity.** The derivative of
`t ↦ ⟨Λ_{A₀ + t H} g, h⟩` at `0` is `∫ ∇u_h · H ∇u_g`, with `u_g`, `u_h` the weak
`A₀`-harmonic lifts. -/
theorem hasDerivAt_dtnPairing {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) :
    HasDerivAt (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h)
      (h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
        (weakAnisoDirichletLiftMeas hL hc hE g)) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  set K := (9 * M ^ 2 * (c_min / 2)⁻¹ * ((C_max + c_min / 2) / (c_min / 2))) *
    ‖h1GradLp L g‖ * ‖h1GradLp L h‖
  have hbig : (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h -
      dtnPairing L (fun x => A₀ x + (0 : ℝ) • H x) g h -
      (t - 0) • h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
        (weakAnisoDirichletLiftMeas hL hc hE g)) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    have hev : ∀ᶠ t : ℝ in 𝓝 0, 6 * M * |t| < c_min := by
      have hcont : Continuous fun t : ℝ => 6 * M * |t| := by fun_prop
      exact hcont.continuousAt.eventually_lt_const (by simpa using hc)
    filter_upwards [hev] with t ht
    have h1 := abs_dtnPairing_taylor_le hL hc hE hM hH ht.le g h
    simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg t)]
    refine h1.trans (le_of_eq ?_)
    simp only [K]; ring
  refine hbig.trans_isLittleO ?_
  simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)

/-- Complexified (bilinear) weak DtN pairing on `H¹(Q_L; ℂ)`. -/
noncomputable def dtnPairingC (L : ℝ) (A : AnisoMatR 3) (g h : H1Box3C L) : ℂ :=
  ((dtnPairing L A g.1 h.1 - dtnPairing L A g.2 h.2 : ℝ) : ℂ) +
    Complex.I * ((dtnPairing L A g.1 h.2 + dtnPairing L A g.2 h.1 : ℝ) : ℂ)

/-- Complex version of `hasDerivAt_dtnPairing`. -/
theorem hasDerivAt_dtnPairingC {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3C L) :
    HasDerivAt (fun t : ℝ => dtnPairingC L (fun x => A₀ x + t • H x) g h)
      (h1AnisoBilinC L H (weakAnisoDirichletLiftMeasC hL hc hE h)
        (weakAnisoDirichletLiftMeasC hL hc hE g)) 0 := by
  have hd := fun a b : H1Box3 L => hasDerivAt_dtnPairing hL hc hE hM hH a b
  have h1 := ((hd g.1 h.1).sub (hd g.2 h.2)).ofReal_comp
  have h2 := (((hd g.1 h.2).add (hd g.2 h.1)).ofReal_comp).const_mul Complex.I
  have h3 := h1.add h2
  unfold dtnPairingC h1AnisoBilinC weakAnisoDirichletLiftMeasC
  refine h3.congr_deriv ?_
  push_cast
  ring

end Frechet

/-! ### Section 2: from the nonlinear weak DtN map to solenoidal tensor tomography -/

section Bridge

open MathlibExt.Analysis.IntegralGeometry.TensorTomography3D

/-- A real matrix field viewed as a complex rank-two tensor field. -/
def matToTensor (H : AnisoMatR 3) : SymTensor 2 3 :=
  fun x idx => ((H x (idx 0) (idx 1) : ℝ) : ℂ)

private lemma contDiff_dirDeriv_one {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (i : Fin 3) :
    ContDiff ℝ 1 (dirDeriv b3 i u) := by
  have h : ContDiff ℝ 1 (fun z => fderiv ℝ u z) := hu.fderiv_right (by norm_num)
  exact h.clm_apply contDiff_const

private lemma b3_eq_single (i : Fin 3) : b3 i = EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [b3, EuclideanSpace.basisFun_apply]

private lemma gradVec_re {u : R3 → ℂ} (hu : ContDiff ℝ 1 u) (x : R3) (i : Fin 3) :
    gradVec (fun z => (u z).re) x i = (dirDeriv b3 i u x).re := by
  have hd := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hc := Complex.reCLM.hasFDerivAt.comp x hd
  unfold gradVec dirDeriv
  change (fderiv ℝ (Complex.reCLM ∘ u) x) _ = _
  rw [hc.fderiv, b3_eq_single]
  rfl

private lemma gradVec_im {u : R3 → ℂ} (hu : ContDiff ℝ 1 u) (x : R3) (i : Fin 3) :
    gradVec (fun z => (u z).im) x i = (dirDeriv b3 i u x).im := by
  have hd := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hc := Complex.imCLM.hasFDerivAt.comp x hd
  unfold gradVec dirDeriv
  change (fderiv ℝ (Complex.imCLM ∘ u) x) _ = _
  rw [hc.fderiv, b3_eq_single]
  rfl

private lemma isAnisoElliptic_one : IsAnisoElliptic 1 1 (fun _ : R3 => (1 : Matrix _ _ ℝ)) := by
  intro x
  refine ⟨Matrix.isSymm_one, fun v => ?_⟩
  simp [dotProduct, pow_two]

/-- The identity conductivity is measurable and uniformly elliptic on every cube. -/
theorem isMeasurableAnisoElliptic_one (L : ℝ) :
    IsMeasurableAnisoElliptic L 1 1 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  isMeasurableAnisoElliptic_of_continuous (fun _ _ => continuous_const) isAnisoElliptic_one

private lemma lift_one_eq_self {L : ℝ} (hL : 0 < L) {v : R3 → ℝ} (hv : ContDiff ℝ 2 v)
    (hharm : ∀ x ∈ boxSetND b3 L,
      ∑ i : Fin 3, fderiv ℝ (fun z => gradVec v z i) x (EuclideanSpace.single i 1) = 0) :
    weakAnisoDirichletLiftMeas hL one_pos (isMeasurableAnisoElliptic_one L)
      (embH1 L hL v (hv.of_le (by norm_num))) = embH1 L hL v (hv.of_le (by norm_num)) := by
  refine (weakAnisoDirichletLiftMeas_unique hL one_pos (isMeasurableAnisoElliptic_one L)
    (by simp) fun e he => ?_).symm
  refine (h1AnisoBilin_embH1_eq_neg_div (A := fun _ => 1) hL one_pos (fun _ _ => contDiff_const)
    isAnisoElliptic_one hv he).trans ?_
  rw [neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hdiv : divAnisoOpR (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) v x =
      ∑ i : Fin 3, fderiv ℝ (fun z => gradVec v z i) x (EuclideanSpace.single i 1) := by
    unfold divAnisoOpR
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.one_apply_ne hj.symm]
    · simp
  rw [hdiv, hharm x hx, zero_mul]

/-- Entire functions harmonic on `Q_L` are their own weak Dirichlet lifts for `A₀ = I₃`. -/
theorem weakAnisoDirichletLiftMeasC_one_harmonic {L : ℝ} (hL : 0 < L) {u : R3 → ℂ}
    (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x ∈ boxSetND b3 L, ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u) x = 0) :
    weakAnisoDirichletLiftMeasC hL one_pos (isMeasurableAnisoElliptic_one L)
      (embH1C L hL u (hu.of_le (by norm_num))) = embH1C L hL u (hu.of_le (by norm_num)) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hre : ContDiff ℝ 2 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have him : ContDiff ℝ 2 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  refine Prod.ext (lift_one_eq_self hL hre fun x hx => ?_)
    (lift_one_eq_self hL him fun x hx => ?_)
  · have h : ∀ i : Fin 3, fderiv ℝ (fun z => gradVec (fun x => (u x).re) z i) x
        (EuclideanSpace.single i 1) = (dirDeriv b3 i (dirDeriv b3 i u) x).re := fun i => by
      rw [← gradVec_re (contDiff_dirDeriv_one hu i) x i]
      simp only [gradVec_re hu1]
      rfl
    simp only [h, ← Complex.re_sum, hharm x hx, Complex.zero_re]
  · have h : ∀ i : Fin 3, fderiv ℝ (fun z => gradVec (fun x => (u x).im) z i) x
        (EuclideanSpace.single i 1) = (dirDeriv b3 i (dirDeriv b3 i u) x).im := fun i => by
      rw [← gradVec_im (contDiff_dirDeriv_one hu i) x i]
      simp only [gradVec_im hu1]
      rfl
    simp only [h, ← Complex.im_sum, hharm x hx, Complex.zero_im]

private lemma integrable_pert_integrand {L M : ℝ} {H : AnisoMatR 3} (hH : IsBddSymmPert L M H)
    {u v : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Integrable (fun x => dotProduct (gradVec u x) ((H x).mulVec (gradVec v x))) (μBox3 L) := by
  have heq : (fun x => dotProduct (gradVec u x) ((H x).mulVec (gradVec v x))) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, H x i j * (gradVec u x i * gradVec v x j) := by
    funext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hc : Continuous fun x => gradVec u x i * gradVec v x j :=
    (continuous_gradVec_coord_h1 hu i).mul (continuous_gradVec_coord_h1 hv j)
  refine ((memLp_two_μBox3_of_continuous L hc).integrable one_le_two).bdd_mul (c := M)
    (hH.1 i j) ?_
  filter_upwards [hH.2] with x hx
  exact hx.2 i j

/-- The complex weak form of a bounded measurable matrix field on embedded `C¹` functions is the
linearized Calderón pairing. -/
theorem h1AnisoBilinC_embH1C_eq_linCalderonPair {L M : ℝ} (hL : 0 < L) {H : AnisoMatR 3}
    (hH : IsBddSymmPert L M H) {u v : R3 → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    h1AnisoBilinC L H (embH1C L hL u hu) (embH1C L hL v hv) =
      linCalderonPair L (matToTensor H) u v := by
  have hur : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  have hvr : ContDiff ℝ 1 (fun x => (v x).re) := Complex.reCLM.contDiff.comp hv
  have hvi : ContDiff ℝ 1 (fun x => (v x).im) := Complex.imCLM.contDiff.comp hv
  unfold h1AnisoBilinC embH1C
  rw [h1AnisoBilin_embH1 hL H hur hvr, h1AnisoBilin_embH1 hL H hui hvi,
    h1AnisoBilin_embH1 hL H hur hvi, h1AnisoBilin_embH1 hL H hui hvr]
  unfold anisoWeakBilin anisoWeakEnergy linCalderonPair
  have i1 := integrable_pert_integrand hH hur hvr
  have i2 := integrable_pert_integrand hH hui hvi
  have i3 := integrable_pert_integrand hH hur hvi
  have i4 := integrable_pert_integrand hH hui hvr
  rw [← integral_sub i1 i2, ← integral_add i3 i4, ← integral_complex_ofReal,
    ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (i1.sub i2).ofReal ((i3.add i4).ofReal.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dotProduct, Matrix.mulVec, gradVec_re hu, gradVec_im hu, gradVec_re hv,
    gradVec_im hv, matToTensor, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz : ∀ z : ℂ, z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := fun z => by
    rw [mul_comm]; exact (Complex.re_add_im z).symm
  have hsplit : ∀ (a : ℂ) (p q : ℂ), a * p * q =
      a * ((p.re : ℂ) + Complex.I * (p.im : ℂ)) * ((q.re : ℂ) + Complex.I * (q.im : ℂ)) :=
    fun a p q => by rw [← hz p, ← hz q]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit _ _ _]
  simp only [Fin.sum_univ_three]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Derivative of the nonlinear weak DtN map at the identity on harmonic data.** For `u₁, u₂`
harmonic on `Q_L`, the derivative at `t = 0` of the nonlinear pairing of `I₃ + t H` against the
traces of `u₂` and `u₁` is the linearized Calderón pairing. -/
theorem hasDerivAt_dtnPairingC_one_harmonic {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) {u₁ u₂ : R3 → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (h₁ : ∀ x ∈ boxSetND b3 L, ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₁) x = 0)
    (h₂ : ∀ x ∈ boxSetND b3 L, ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₂) x = 0) :
    HasDerivAt (fun t : ℝ => dtnPairingC L (fun x => 1 + t • H x)
        (embH1C L hL u₂ (hu₂.of_le (by norm_num))) (embH1C L hL u₁ (hu₁.of_le (by norm_num))))
      (linCalderonPair L (matToTensor H) u₁ u₂) 0 := by
  have h := hasDerivAt_dtnPairingC hL one_pos (isMeasurableAnisoElliptic_one L) hM hH
    (embH1C L hL u₂ (hu₂.of_le (by norm_num))) (embH1C L hL u₁ (hu₁.of_le (by norm_num)))
  rwa [weakAnisoDirichletLiftMeasC_one_harmonic hL hu₁ h₁,
    weakAnisoDirichletLiftMeasC_one_harmonic hL hu₂ h₂,
    h1AnisoBilinC_embH1C_eq_linCalderonPair hL hH] at h

/-- The nonlinear weak DtN maps of `I₃ + t H` agree with that of `I₃` to first order at `t = 0`,
tested on all real `C²` boundary data. -/
def DtNFirstOrderVanishes (L : ℝ) (hL : 0 < L) (H : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    HasDerivAt (fun t : ℝ => dtnPairing L (fun x => 1 + t • H x)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) 0 0

/-- First-order agreement of the nonlinear DtN maps kills the linearized Calderón pairing on all
pairs of functions harmonic on `Q_L`. -/
theorem linCalderonPair_eq_zero_of_firstOrder {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hfirst : DtNFirstOrderVanishes L hL H)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (h₁ : ∀ x ∈ boxSetND b3 L, ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₁) x = 0)
    (h₂ : ∀ x ∈ boxSetND b3 L, ∑ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i u₂) x = 0) :
    linCalderonPair L (matToTensor H) u₁ u₂ = 0 := by
  have h1r : ContDiff ℝ 2 (fun x => (u₁ x).re) := Complex.reCLM.contDiff.comp hu₁
  have h1i : ContDiff ℝ 2 (fun x => (u₁ x).im) := Complex.imCLM.contDiff.comp hu₁
  have h2r : ContDiff ℝ 2 (fun x => (u₂ x).re) := Complex.reCLM.contDiff.comp hu₂
  have h2i : ContDiff ℝ 2 (fun x => (u₂ x).im) := Complex.imCLM.contDiff.comp hu₂
  have hd := hasDerivAt_dtnPairingC_one_harmonic hL hM hH hu₁ hu₂ h₁ h₂
  refine hd.unique ?_
  have a1 := ((hfirst _ _ h2r h1r).sub (hfirst _ _ h2i h1i)).ofReal_comp
  have a2 := (((hfirst _ _ h2r h1i).add (hfirst _ _ h2i h1r)).ofReal_comp).const_mul Complex.I
  refine (a1.add a2).congr_deriv ?_
  simp

private lemma isSymTensor_matToTensor {H : AnisoMatR 3} (hsym : ∀ x, (H x).IsSymm) (x : R3) :
    IsSymTensor (matToTensor H x) := by
  rw [isSymTensor_iff_swap]
  intro i j
  have := congrFun (congrFun (hsym x) i) j
  simpa [matToTensor, Matrix.transpose_apply] using this

private lemma matToTensor_memLp {L M : ℝ} {H : AnisoMatR 3} (hH : IsBddSymmPert L M H)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) (idx : Fin 2 → Fin 3) (p : ℝ≥0∞) :
    MemLp (fun x => matToTensor H x idx) p volume := by
  have hind : (fun x => matToTensor H x idx) =
      (boxSetND b3 L).indicator (fun x => matToTensor H x idx) := by
    funext x
    by_cases hx : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; simp [matToTensor, hsupp x hx]
  rw [hind, memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet]
  refine MemLp.of_bound
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hH.1 (idx 0) (idx 1))) M ?_
  filter_upwards [hH.2] with x hx
  simpa [matToTensor] using hx.2 (idx 0) (idx 1)

/-- **From the nonlinear weak DtN map to the infinitesimal gauge.** If `Λ_{I₃ + t H}` agrees with
`Λ_{I₃}` to first order at `t = 0`, for a bounded measurable symmetric `H` supported in `Q_L`,
then at every nonzero frequency the solenoidal projection and the Saint-Venant tensor of
`𝓕 (tr H · I - H)` vanish, and `𝓕 H ξ` is an infinitesimal diffeomorphism gauge. -/
theorem nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) (hfirst : DtNFirstOrderVanishes L hL H)
    {ξ : R3} (hξ : ξ ≠ 0) :
    solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
      saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
      ∃ w : Fin 3 → ℂ,
        (fun idx => 𝓕 (fun x => matToTensor H x idx) ξ) = fourierAnisoGauge ξ w :=
  (linearized_aniso_calderon_kernel_characterization_3D hL).2 (matToTensor H)
    (fun idx => memLp_one_iff_integrable.mp (matToTensor_memLp hH hsupp idx 1))
    (isSymTensor_matToTensor hsym)
    (fun x hx idx => by simp [matToTensor, hsupp x hx])
    (fun _ _ hu₁ hu₂ h₁ h₂ => linCalderonPair_eq_zero_of_firstOrder hL hM hH hfirst
      (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) h₁ h₂) ξ hξ

/-- **Solenoidal uniqueness from the nonlinear weak DtN map.** If in addition `tr H · I - H` is
solenoidal at every nonzero frequency, then `H = 0` almost everywhere. -/
theorem nonlinear_aniso_dtn_solenoidal_uniqueness_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) (hfirst : DtNFirstOrderVanishes L hL H)
    (hsol : ∀ ξ : R3, ξ ≠ 0 →
      solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) =
        fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) :
    H =ᵐ[volume] 0 := by
  have h := linearized_aniso_calderon_solenoidal_uniqueness_3D hL
    (fun idx => memLp_one_iff_integrable.mp (matToTensor_memLp hH hsupp idx 1))
    (fun idx => matToTensor_memLp hH hsupp idx 2) (isSymTensor_matToTensor hsym)
    (fun x hx idx => by simp [matToTensor, hsupp x hx])
    (fun _ _ hu₁ hu₂ h₁ h₂ => linCalderonPair_eq_zero_of_firstOrder hL hM hH hfirst
      (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) h₁ h₂) hsol
  have hall := eventually_all.mpr h
  filter_upwards [hall] with x hx
  ext i j
  simpa [matToTensor] using hx ![i, j]

/-- **Closed-form reconstruction from derivatives of the nonlinear weak DtN map.** At every
`ξ ≠ 0`, three directional derivatives of the nonlinear pairing on harmonic exponentials recover
the solenoidal part of `𝓕 (tr H · I - H) ξ`. -/
theorem nonlinear_aniso_dtn_solenoidal_recon_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0)
    {ξ : R3} (hξ : ξ ≠ 0) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : b 2 = (‖ξ‖⁻¹ : ℝ) • ξ) :
    sharafutdinovRecon3D 2 b (fun r : Fin 3 =>
        (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
          deriv (fun t : ℝ => dtnPairingC L (fun x => 1 + t • H x)
            (embH1C L hL (cgoHarmWave2 ξ (probeOrthDir b r)) (contDiff_cgoHarmWave _ 1))
            (embH1C L hL (cgoHarmWave1 ξ (probeOrthDir b r)) (contDiff_cgoHarmWave _ 1))) 0) =
      solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) := by
  rw [← linearized_aniso_calderon_exact_recon_3D (L := L) (H := matToTensor H)
    (fun idx => memLp_one_iff_integrable.mp (matToTensor_memLp hH hsupp idx 1))
    (isSymTensor_matToTensor hsym) (fun x hx idx => by simp [matToTensor, hsupp x hx]) hξ b hb2]
  congr 1
  funext r
  have horth : ⟪ξ, probeOrthDir b r⟫ = 0 := by
    have h := inner_probeOrthDir_b2 b r
    rw [hb2, real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hξ))
  obtain ⟨-, -, h1, h2⟩ := cgoHarmWave_smooth_and_harmonic (norm_probeOrthDir b r) horth
  exact congrArg _ (hasDerivAt_dtnPairingC_one_harmonic hL hM hH
    (u₁ := cgoHarmWave1 ξ (probeOrthDir b r)) (u₂ := cgoHarmWave2 ξ (probeOrthDir b r))
    (contDiff_cgoHarmWave _ 2) (contDiff_cgoHarmWave _ 2) (fun x _ => h1 x)
    (fun x _ => h2 x)).deriv

end Bridge

/-! ### Section 3a: the tangential cofactor block and its invariance -/

section Cofactor

/-- The tangential Schur complement `M_T - M₂₂⁻¹ M_{T2} M_{2T}` of a `3 × 3` matrix. -/
noncomputable def schurTanMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 0 - (M 2 2)⁻¹ * M 0 2 ^ 2, M 0 1 - (M 2 2)⁻¹ * (M 0 2 * M 1 2);
     M 0 1 - (M 2 2)⁻¹ * (M 0 2 * M 1 2), M 1 1 - (M 2 2)⁻¹ * M 1 2 ^ 2]

/-- The boundary cofactor matrix `M₂₂ M_T - M_{T2} M_{2T}` of a `3 × 3` matrix. -/
def bdryCofactorMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 2 2 * M 0 0 - M 0 2 ^ 2, M 2 2 * M 0 1 - M 0 2 * M 1 2;
     M 2 2 * M 0 1 - M 0 2 * M 1 2, M 2 2 * M 1 1 - M 1 2 ^ 2]

/-- Tangential Schur complement of a conductivity at a point. -/
noncomputable def schurTan (A : AnisoMatR 3) (p : R3) : Matrix (Fin 2) (Fin 2) ℝ :=
  schurTanMat (A p)

/-- Boundary cofactor matrix of a conductivity at a point. -/
def bdryCofactor2 (A : AnisoMatR 3) (p : R3) : Matrix (Fin 2) (Fin 2) ℝ :=
  bdryCofactorMat (A p)

theorem bdryCofactorMat_eq_smul_schurTanMat {M : Matrix (Fin 3) (Fin 3) ℝ} (h : M 2 2 ≠ 0) :
    bdryCofactorMat M = M 2 2 • schurTanMat M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bdryCofactorMat, schurTanMat] <;> field_simp

/-- For symmetric `M`, the matrix `bdryCofactorMat M` carries exactly the tangential block of
`(det M) M⁻¹ = adj M`, the metric attached to a three-dimensional conductivity. -/
theorem bdryCofactorMat_eq_adjugate {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    bdryCofactorMat M = !![M.adjugate 1 1, -M.adjugate 0 1; -M.adjugate 0 1, M.adjugate 0 0] := by
  have h : ∀ i j, M j i = M i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bdryCofactorMat, Matrix.adjugate_fin_three, h 0 2, h 1 2, h 0 1] <;> ring

/-- Equality of the boundary cofactor matrices is equality of the tangential blocks of the
metrics `(det M) M⁻¹`. -/
theorem bdryCofactorMat_eq_iff_metric {M N : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) (hMd : M.det ≠ 0) (hNd : N.det ≠ 0) :
    bdryCofactorMat M = bdryCofactorMat N ↔
      metricOfCond3D M 0 0 = metricOfCond3D N 0 0 ∧
      metricOfCond3D M 0 1 = metricOfCond3D N 0 1 ∧
      metricOfCond3D M 1 1 = metricOfCond3D N 1 1 := by
  have hadj : ∀ {K : Matrix (Fin 3) (Fin 3) ℝ}, K.det ≠ 0 → metricOfCond3D K = K.adjugate :=
    fun {K} hK => by
      unfold metricOfCond3D
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hK, one_smul]
  rw [hadj hMd, hadj hNd, bdryCofactorMat_eq_adjugate hM, bdryCofactorMat_eq_adjugate hN]
  constructor
  · intro h
    have h00 : M.adjugate 1 1 = N.adjugate 1 1 := congrFun (congrFun h 0) 0
    have h01 : -M.adjugate 0 1 = -N.adjugate 0 1 := congrFun (congrFun h 0) 1
    have h11 : M.adjugate 0 0 = N.adjugate 0 0 := congrFun (congrFun h 1) 1
    exact ⟨h11, neg_inj.mp h01, h00⟩
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]

/-- **Algebraic invariance.** Pushing a symmetric `M` forward by a matrix `J` that fixes the two
tangential basis vectors and has nonzero normal entry does not change the boundary cofactor. -/
theorem bdryCofactorMat_pushforwardMatAt {J M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (h0 : ∀ i, J i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0)
    (h1 : ∀ i, J i 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1) (h2 : J 2 2 ≠ 0) :
    bdryCofactorMat (pushforwardMatAt J M) = bdryCofactorMat M := by
  have h : ∀ i j, M j i = M i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  have hdet : J.det = J 2 2 := by
    rw [Matrix.det_fin_three]; simp [h0, h1]
  have habs : (|J 2 2|⁻¹) ^ 2 * J 2 2 ^ 2 = 1 := by
    rw [← sq_abs (J 2 2), ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr h2), one_pow]
  have hent : ∀ i j, pushforwardMatAt J M i j =
      |J 2 2|⁻¹ * ∑ k : Fin 3, (∑ l : Fin 3, J i l * M l k) * J j k := fun i j => by
    simp [pushforwardMatAt, hdet, Matrix.mul_apply, Matrix.transpose_apply]
  generalize |J 2 2|⁻¹ = c at hent habs
  have hs : ∀ i j, bdryCofactorMat (pushforwardMatAt J M) i j =
      (c ^ 2 * J 2 2 ^ 2) * bdryCofactorMat M i j := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [bdryCofactorMat, hent, Fin.sum_univ_three, h0, h1, h 0 2, h 1 2, h 0 1] <;> ring
  ext i j
  rw [hs, habs, one_mul]

end Cofactor

/-! ### Section 3b: reconstruction when the mixed entries vanish at the boundary point -/

section GaugeFixed

/-- The boundary cofactor quadratic form at `p`, evaluated at a tangential frequency `ξ`. -/
def bdryCofactorQuad (A : AnisoMatR 3) (p : R3) (ξ : R2) : ℝ :=
  bdryCofactor2 A p 0 0 * ξ 0 ^ 2 + 2 * bdryCofactor2 A p 0 1 * (ξ 0 * ξ 1) +
    bdryCofactor2 A p 1 1 * ξ 1 ^ 2

/-- Hölder continuity at the point `p` along the cube `Q_L`. -/
def IsHolderAtOnBox (L : ℝ) (p : R3) (α : ℝ) (f : R3 → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ boxSetND b3 L, |f x - f p| ≤ C * ‖x - p‖ ^ α

/-- The DtN energy of `A` on the oscillating boundary data of frequency `ξ` and scale `s`
concentrated at the boundary point `(x₀, -L/2)`. -/
noncomputable def bdryProbeEnergy {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    (x₀ ξ : R2) (s : ℝ) : ℝ :=
  weakAnisoDtNPairing hL hc hA hE
      (embH1 L hL (roughWkbCosBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num)))
      (embH1 L hL (roughWkbCosBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num))) +
    weakAnisoDtNPairing hL hc hA hE
      (embH1 L hL (roughWkbSinBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num)))
      (embH1 L hL (roughWkbSinBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num)))

private lemma elliptic_quad_pos {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (p : R3) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((A p).mulVec v) := by
  refine lt_of_lt_of_le (mul_pos hc ?_) ((hE p).2 v).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
    simpa using sq_pos_of_ne_zero hi⟩

private lemma elliptic_apply_two_pos {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (p : R3) : 0 < A p 2 2 := by
  have h := elliptic_quad_pos hc hE p (v := ![0, 0, 1])
    (fun h => by simpa using congrFun h 2)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h

private lemma elliptic_symm {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A) (p : R3)
    (i j : Fin 3) : A p j i = A p i j := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (hE p).1 i) j

private lemma exists_uniform_holder {L α : ℝ} {p : R3} {A : AnisoMatR 3}
    (h : ∀ i j : Fin 3, IsHolderAtOnBox L p α (fun x => A x i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A x i j - A p i j| ≤ C * ‖x - p‖ ^ α := by
  choose C hC0 hC using h
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j,
    fun x hx i j => (hC i j x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  exact (Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC0 i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, C i j)
    (fun i _ => Finset.sum_nonneg fun j _ => hC0 i j) (Finset.mem_univ i))

private lemma tendsto_bdryProbeEnergy_of_mixed_zero {L c C α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A x i j))
    (h02 : A (pt3 x₀ (-L / 2)) 0 2 = 0) (h12 : A (pt3 x₀ (-L / 2)) 1 2 = 0)
    {ξ : R2} (hξ : ξ ≠ 0) :
    Tendsto (bdryProbeEnergy hL hc hA hE x₀ ξ) (𝓝[>] 0)
      (𝓝 (roughTanMass * Real.sqrt (bdryCofactorQuad A (pt3 x₀ (-L / 2)) ξ))) := by
  obtain ⟨LA, hLA, hLAb⟩ := exists_uniform_holder hhol
  set p₀ := pt3 x₀ (-L / 2)
  have h22 := elliptic_apply_two_pos hc hE p₀
  set Q₀ := A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 with hQ₀
  have hQ : 0 < Q₀ := by
    have h := elliptic_quad_pos hc hE p₀ (v := ![ξ 0, ξ 1, 0]) (fun h => hξ (by
      ext j
      fin_cases j
      · simpa using congrFun h 0
      · simpa using congrFun h 1))
    have he : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) = Q₀ := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, elliptic_symm hE p₀ 0 1, hQ₀]
      ring
    rwa [he] at h
  set ρ := Real.sqrt (Q₀ / A p₀ 2 2)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (div_pos hQ h22)
  have heik : A p₀ 2 2 * ρ ^ 2 = Q₀ := by
    dsimp only [ρ]; rw [Real.sq_sqrt (div_nonneg hQ.le h22.le)]; field_simp
  have hquad : bdryCofactorQuad A p₀ ξ = A p₀ 2 2 * Q₀ := by
    simp [bdryCofactorQuad, bdryCofactor2, bdryCofactorMat, h02, h12, hQ₀]; ring
  rw [hquad, tendsto_iff_norm_sub_tendsto_zero]
  set K := roughBdryAsympC L (L / 2) c C LA ρ ‖ξ‖
  have hlim : Tendsto (fun s : ℝ => K * (s ^ α + s)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => K * (s ^ α + s)) (𝓝 0) (𝓝 (K * ((0 : ℝ) ^ α + 0))) :=
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).add continuousAt_id).const_mul K
    rw [Real.zero_rpow hα0.ne', add_zero, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
  have hm : 0 < min 1 (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)) :=
    lt_min one_pos (lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1))
  filter_upwards [Ioo_mem_nhdsGT hm] with s hs
  have hs1 := hs.2.trans_le (min_le_left _ _)
  have hs2 := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact rough_holder_aniso_bdry_energy_asymp_3D_H1 hL (by positivity) (by linarith) hs.1 hs1.le
    hα0 hα1 hc hLA hA hE (by linarith) (by linarith) ⟨h02, h12⟩ hLAb hρ heik

end GaugeFixed

/-! ### Section 3c: an explicit boundary-fixing shear of the cube -/

section Shear

/-- The scalar shear profile `θ(x₂ + L/2) β(x)` with `θ(t) = t χ(t)`. -/
noncomputable def shearProfile (L : ℝ) (χ : ContDiffBump (0 : ℝ)) {p : R3} (β : ContDiffBump p)
    (x : R3) : ℝ :=
  ((x 2 + L / 2) * χ (x 2 + L / 2)) * β x

/-- The boundary shear `x ↦ x + θ(x₂ + L/2) β(x) b`. -/
noncomputable def bdryShear (L : ℝ) (χ : ContDiffBump (0 : ℝ)) {p : R3} (β : ContDiffBump p)
    (b : R3) (x : R3) : R3 :=
  x + shearProfile L χ β x • b

variable {L : ℝ} {χ : ContDiffBump (0 : ℝ)} {p : R3} {β : ContDiffBump p} {b : R3}

private lemma contDiff_coord (i : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : R3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_height {n : ℕ∞} :
    ContDiff ℝ n (fun x : R3 => (x 2 + L / 2) * χ (x 2 + L / 2)) :=
  ((contDiff_coord 2).add contDiff_const).mul
    (χ.contDiff.comp ((contDiff_coord 2).add contDiff_const))

private lemma contDiff_shearProfile {n : ℕ∞} : ContDiff ℝ n (shearProfile L χ β) :=
  contDiff_height.mul β.contDiff

private lemma contDiff_bdryShear {n : ℕ∞} : ContDiff ℝ n (bdryShear L χ β b) :=
  contDiff_id.add (contDiff_shearProfile.smul contDiff_const)

private lemma abs_height_le (t : ℝ) : |t * χ t| ≤ χ.rOut := by
  by_cases h : χ.rOut ≤ |t|
  · rw [χ.zero_of_le_dist (by simpa [Real.dist_eq] using h)]
    simpa using χ.rOut_pos.le
  · push Not at h
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    calc |t| * χ t ≤ |t| * 1 := mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg t)
      _ ≤ χ.rOut := by linarith

private lemma abs_height_le_self (t : ℝ) : |t * χ t| ≤ |t| := by
  rw [abs_mul, abs_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_right (abs_nonneg t) χ.le_one

private lemma abs_shearProfile_le (x : R3) : |shearProfile L χ β x| ≤ χ.rOut := by
  unfold shearProfile
  rw [abs_mul, abs_of_nonneg (β.nonneg' x)]
  exact (mul_le_of_le_one_right (abs_nonneg _) β.le_one).trans (abs_height_le _)

private lemma abs_shearProfile_le_height (x : R3) :
    |shearProfile L χ β x| ≤ |x 2 + L / 2| := by
  unfold shearProfile
  rw [abs_mul, abs_of_nonneg (β.nonneg' x)]
  exact (mul_le_of_le_one_right (abs_nonneg _) β.le_one).trans (abs_height_le_self _)

private lemma bdryShear_apply_two (hb : b 2 = 0) (x : R3) : bdryShear L χ β b x 2 = x 2 := by
  simp [bdryShear, hb]

/-- Quantitative smallness that makes the shear a diffeomorphism: the normal cutoff height times
the Lipschitz constant of the tangential cutoff times `‖b‖` is at most one half. -/
private lemma bdryShear_injective {K : NNReal} (hK : LipschitzWith K β) (hb : b 2 = 0)
    (hsmall : χ.rOut * K * ‖b‖ ≤ 1 / 2) : Function.Injective (bdryShear L χ β b) := by
  intro x y hxy
  have h2 : x 2 = y 2 := by
    rw [← bdryShear_apply_two (L := L) (χ := χ) (β := β) hb x, hxy, bdryShear_apply_two hb]
  have hsub : x - y = (shearProfile L χ β y - shearProfile L χ β x) • b := by
    unfold bdryShear at hxy
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, hxy, add_comm]
  have hprof : |shearProfile L χ β y - shearProfile L χ β x| ≤ χ.rOut * (K * ‖x - y‖) := by
    unfold shearProfile
    rw [h2, ← mul_sub, abs_mul]
    refine mul_le_mul (abs_height_le _) ?_ (abs_nonneg _) χ.rOut_pos.le
    have := hK.dist_le_mul y x
    rwa [Real.dist_eq, dist_comm, dist_eq_norm] at this
  have hle : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
    calc ‖x - y‖ = |shearProfile L χ β y - shearProfile L χ β x| * ‖b‖ := by
          conv_lhs => rw [hsub]
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ χ.rOut * (K * ‖x - y‖) * ‖b‖ := mul_le_mul_of_nonneg_right hprof (norm_nonneg _)
      _ = χ.rOut * K * ‖b‖ * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have h0 : ‖x - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma bdryShear_surjective {K : NNReal} (hK : LipschitzWith K β) (hb : b 2 = 0)
    (hsmall : χ.rOut * K * ‖b‖ ≤ 1 / 2) : Function.Surjective (bdryShear L χ β b) := by
  intro y
  let h := (y 2 + L / 2) * χ (y 2 + L / 2)
  let T : R3 → R3 := fun x => y - (h * β x) • b
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    have hz : T x - T z = (h * (β z - β x)) • b := by
      simp only [T, mul_sub, sub_smul]; abel
    rw [dist_eq_norm, hz, norm_smul, Real.norm_eq_abs, abs_mul]
    have h1 : |β z - β x| ≤ K * dist x z := by
      have := hK.dist_le_mul z x
      rwa [Real.dist_eq, dist_comm z x] at this
    calc |h| * |β z - β x| * ‖b‖ ≤ χ.rOut * (K * dist x z) * ‖b‖ := by
          gcongr
          · exact χ.rOut_pos.le
          · exact abs_height_le _
      _ = χ.rOut * K * ‖b‖ * dist x z := by ring
      _ ≤ 1 / 2 * dist x z := mul_le_mul_of_nonneg_right hsmall dist_nonneg
      _ = ((1 / 2 : NNReal) : ℝ) * dist x z := by norm_num
  refine ⟨hT.fixedPoint T, ?_⟩
  set x := hT.fixedPoint T
  have hx : y - (h * β x) • b = x := hT.fixedPoint_isFixedPt
  have h2 : x 2 = y 2 := by rw [← hx]; simp [hb]
  unfold bdryShear shearProfile
  rw [h2]
  change x + (h * β x) • b = y
  nth_rewrite 1 [← hx]
  abel

private lemma fderiv_bdryShear (x : R3) :
    fderiv ℝ (bdryShear L χ β b) x =
      ContinuousLinearMap.id ℝ R3 + (fderiv ℝ (shearProfile L χ β) x).smulRight b := by
  have hd : DifferentiableAt ℝ (shearProfile L χ β) x :=
    (contDiff_shearProfile (n := 1)).differentiable (by norm_num) x
  exact ((hasFDerivAt_id x).add (hd.hasFDerivAt.smul_const b)).fderiv

private lemma det_id_add_smulRight (f : R3 →L[ℝ] ℝ) (v : R3) :
    (ContinuousLinearMap.id ℝ R3 + f.smulRight v).det = 1 + f v := by
  have h := LinearMap.transvection.det (f : R3 →ₗ[ℝ] ℝ) v
  rw [ContinuousLinearMap.coe_coe] at h
  rw [← h]
  unfold ContinuousLinearMap.det
  congr 1

private lemma abs_fderiv_shearProfile_le {K : NNReal} (hK : LipschitzWith K β) (hb : b 2 = 0)
    (hsmall : χ.rOut * K * ‖b‖ ≤ 1 / 2) (x : R3) :
    |fderiv ℝ (shearProfile L χ β) x b| ≤ 1 / 2 := by
  have h1 : DifferentiableAt ℝ (fun x : R3 => (x 2 + L / 2) * χ (x 2 + L / 2)) x :=
    (contDiff_height (n := 1)).differentiable (by norm_num) x
  have h2 : DifferentiableAt ℝ β x := (β.contDiff (n := 1)).differentiable (by norm_num) x
  have h3 : fderiv ℝ (fun x : R3 => (x 2 + L / 2) * χ (x 2 + L / 2)) x b = 0 := by
    have hline : HasDerivAt (fun t : ℝ => (fun x : R3 => (x 2 + L / 2) * χ (x 2 + L / 2))
        (x + t • b)) (fderiv ℝ (fun x : R3 => (x 2 + L / 2) * χ (x 2 + L / 2)) x b) 0 :=
      h1.hasFDerivAt.hasLineDerivAt b
    have hconst : (fun t : ℝ => (fun x : R3 => (x 2 + L / 2) * χ (x 2 + L / 2)) (x + t • b)) =
        fun _ => (x 2 + L / 2) * χ (x 2 + L / 2) := by
      funext t; simp [hb]
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const _ _)
  have h4 : fderiv ℝ (shearProfile L χ β) x b =
      ((x 2 + L / 2) * χ (x 2 + L / 2)) * fderiv ℝ β x b := by
    have h := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    have h' : fderiv ℝ (shearProfile L χ β) x = _ := h
    rw [h']
    simp [h3]
  rw [h4, abs_mul]
  calc |(x 2 + L / 2) * χ (x 2 + L / 2)| * |fderiv ℝ β x b|
      ≤ χ.rOut * (K * ‖b‖) := by
        refine mul_le_mul (abs_height_le _) ?_ (abs_nonneg _) χ.rOut_pos.le
        exact ((fderiv ℝ β x).le_opNorm b).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))
    _ = χ.rOut * K * ‖b‖ := by ring
    _ ≤ 1 / 2 := hsmall

/-- A smooth diffeomorphism of `R3` preserving the cube `Q_L`, fixing all six faces pointwise,
equal to the identity outside a ball, and with derivative `[[I₂, b], [0, 1]]` at the boundary
point `p`. -/
structure IsBdryShear (L : ℝ) (p b : R3) (Φ Ψ : R3 → R3) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Φ
  smooth_inv : ContDiff ℝ (⊤ : ℕ∞) Ψ
  left_inv : ∀ x, Ψ (Φ x) = x
  right_inv : ∀ x, Φ (Ψ x) = x
  mem_iff : ∀ x, Φ x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L
  fix_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
    Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y
  det_pos : ∀ x, 0 < (fderiv ℝ Φ x).det
  fix_pt : Φ p = p
  deriv_pt : ∀ v : R3, fderiv ℝ Φ p v = v + v 2 • b
  eq_id_off : ∃ R : ℝ, ∀ x, x ∉ Metric.closedBall p R → Φ x = x
  dist_inv_le : ∀ x, ‖Ψ x - p‖ ≤ (1 + ‖b‖) * ‖x - p‖

private lemma mem_box_iff {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ j : Fin 3, -L / 2 < x j ∧ x j ≤ L / 2 := by
  have h : ∀ j : Fin 3, ⟪b3 j, x⟫ = x j := fun j => by
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp only [boxSetND, Set.mem_ofPred_eq, h, Set.mem_Ioc]

private lemma boxPoint_apply_self (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 j t y j = t := by
  have h := boxCoordEquiv_inner b3 (j.insertNth t y) j
  have h' : ⟪b3 j, boxPoint b3 j t y⟫ = boxPoint b3 j t y j := by
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [← h']
  unfold boxPoint
  rw [h, Fin.insertNth_apply_same]

private lemma abs_coord_le_norm (x : R3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- **Existence of the boundary shear.** For every point of the open face `{x₂ = -L/2}` of the
cube and every tangential vector `b` there is a smooth diffeomorphism of the cube that fixes the
whole boundary pointwise and has derivative `[[I₂, b], [0, 1]]` at that point. -/
theorem exists_isBdryShear {L : ℝ} (hL : 0 < L) {x₀ : R2} (hx0 : |x₀ 0| < L / 2)
    (hx1 : |x₀ 1| < L / 2) {b : R3} (hb : b 2 = 0) :
    ∃ Φ Ψ : R3 → R3, IsBdryShear L (pt3 x₀ (-L / 2)) b Φ Ψ := by
  set p := pt3 x₀ (-L / 2)
  have hp0 : p 0 = x₀ 0 := pt3_apply_0 _ _
  have hp1 : p 1 = x₀ 1 := pt3_apply_1 _ _
  have hp2 : p 2 = -L / 2 := pt3_apply_2 _ _
  -- margin to the lateral faces
  obtain ⟨m, hm, hm0, hm1⟩ : ∃ m : ℝ, 0 < m ∧ |x₀ 0| + 2 * m < L / 2 ∧
      |x₀ 1| + 2 * m < L / 2 := by
    refine ⟨min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) / 4, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1); positivity
    · have := min_le_left (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|); linarith
    · have := min_le_right (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|); linarith
  let β : ContDiffBump p := ⟨m / 2, m, by positivity, by linarith⟩
  obtain ⟨K, hK⟩ : ∃ K : NNReal, LipschitzWith K β :=
    (β.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport β.hasCompactSupport (by norm_num)
  -- height of the normal cutoff
  set r : ℝ := min L (min (m / (1 + ‖b‖)) (1 / (2 * (K * ‖b‖ + 1))))
  have hr : 0 < r := by
    refine lt_min hL (lt_min (by positivity) (by positivity))
  have hrL : r ≤ L := min_le_left _ _
  have hrm : r * ‖b‖ ≤ m := by
    have h1 : r ≤ m / (1 + ‖b‖) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hrK : r * K * ‖b‖ ≤ 1 / 2 := by
    have h1 : r ≤ 1 / (2 * (K * ‖b‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hinj := bdryShear_injective (L := L) (χ := χ) hK hb hrK
  have hsurj := bdryShear_surjective (L := L) (χ := χ) hK hb hrK
  set Φ := bdryShear L χ β b with hΦ
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_bdryShear
  have hdet : ∀ x, 0 < (fderiv ℝ Φ x).det := fun x => by
    rw [hΦ, fderiv_bdryShear, det_id_add_smulRight]
    have := (abs_le.mp (abs_fderiv_shearProfile_le (L := L) (χ := χ) hK hb hrK x)).1
    linarith
  let Φ' : R3 → R3 ≃L[ℝ] R3 := fun x =>
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℝ Φ x) (hdet x).ne'
  have hΦ' : ∀ x, HasStrictFDerivAt Φ (Φ' x : R3 →L[ℝ] R3) x := fun x => by
    have h : HasStrictFDerivAt Φ (fderiv ℝ Φ x) x :=
      (hΦs.contDiffAt (x := x)).hasStrictFDerivAt_fderiv (by simp)
    simpa only [Φ', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using h
  have hopen : IsOpenMap Φ := isOpenMap_of_hasStrictFDerivAt_equiv hΦ'
  let e : R3 ≃ₜ R3 := (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    hΦs.continuous hopen
  have hleft : ∀ x, e.symm (Φ x) = x := e.symm_apply_apply
  have hright : ∀ x, Φ (e.symm x) = x := e.apply_symm_apply
  -- where the profile vanishes
  have hz_lat : ∀ (x : R3) (i : Fin 3), i ≠ 2 → L / 2 ≤ |x i| → shearProfile L χ β x = 0 := by
    intro x i hi hx
    have hpi : |p i| + 2 * m < L / 2 := by
      fin_cases i
      · simpa [hp0] using hm0
      · simpa [hp1] using hm1
      · exact absurd rfl hi
    have hdist : m ≤ dist x p := by
      rw [dist_eq_norm]
      have h1 := abs_coord_le_norm (x - p) i
      have h2 := abs_sub_abs_le_abs_sub (x i) (p i)
      simp only [PiLp.sub_apply] at h1
      linarith
    unfold shearProfile
    rw [β.zero_of_le_dist hdist, mul_zero]
  have hfix : ∀ x, shearProfile L χ β x = 0 → Φ x = x := fun x hx => by
    simp [hΦ, bdryShear, hx]
  have hz_top : ∀ x : R3, x 2 = L / 2 → shearProfile L χ β x = 0 := fun x hx => by
    unfold shearProfile
    rw [hx, χ.zero_of_le_dist (x := L / 2 + L / 2) (by
      rw [Real.dist_eq, sub_zero, add_halves, abs_of_pos hL]; exact hrL)]
    simp
  have hz_bot : ∀ x : R3, x 2 = -L / 2 → shearProfile L χ β x = 0 := fun x hx => by
    unfold shearProfile
    rw [hx]; ring_nf
  have hpt : Φ p = p := hfix p (hz_bot p hp2)
  refine ⟨Φ, e.symm, hΦs, e.contDiff_symm (fun x => (hΦ' x).hasFDerivAt) hΦs, hleft, hright,
    fun x => ?_, fun j y _ => ⟨hfix _ ?_, hfix _ ?_⟩, hdet, hpt, fun v => ?_,
    ⟨m, fun x hx => hfix x ?_⟩, fun x => ?_⟩
  · -- the cube is preserved
    by_cases hx : shearProfile L χ β x = 0
    · rw [hfix x hx]
    · have hlat : ∀ i : Fin 3, i ≠ 2 → |x i| + m < L / 2 ∧ |Φ x i| < L / 2 := by
        intro i hi
        have hball : dist x p < m := by
          by_contra hcon
          push Not at hcon
          exact hx (by unfold shearProfile; rw [β.zero_of_le_dist hcon, mul_zero])
        have hpi : |p i| + 2 * m < L / 2 := by
          fin_cases i
          · simpa [hp0] using hm0
          · simpa [hp1] using hm1
          · exact absurd rfl hi
        rw [dist_eq_norm] at hball
        have h1 := abs_coord_le_norm (x - p) i
        have h2 := abs_sub_abs_le_abs_sub (x i) (p i)
        simp only [PiLp.sub_apply] at h1
        have h3 : |Φ x i| ≤ |x i| + m := by
          have h4 : Φ x i = x i + shearProfile L χ β x * b i := by simp [hΦ, bdryShear]
          rw [h4]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]
          exact (mul_le_mul (abs_shearProfile_le x) (abs_coord_le_norm b i) (abs_nonneg _)
            hr.le).trans hrm
        constructor <;> linarith
      have h2 : Φ x 2 = x 2 := bdryShear_apply_two hb x
      rw [mem_box_iff, mem_box_iff]
      have key : ∀ j : Fin 3, (-L / 2 < Φ x j ∧ Φ x j ≤ L / 2) ↔ (-L / 2 < x j ∧ x j ≤ L / 2) := by
        intro j
        by_cases hj : j = 2
        · rw [hj, h2]
        · obtain ⟨h3, h4⟩ := hlat j hj
          have h5 : |x j| < L / 2 := by linarith
          rw [abs_lt] at h4 h5
          constructor <;> intro _ <;> constructor <;> linarith
      exact forall_congr' key
  · by_cases hj : j = 2
    · subst hj; exact hz_top _ (boxPoint_apply_self _ _ _)
    · refine hz_lat _ j hj ?_
      rw [boxPoint_apply_self]; exact le_abs_self _
  · by_cases hj : j = 2
    · subst hj; exact hz_bot _ (boxPoint_apply_self _ _ _)
    · refine hz_lat _ j hj ?_
      rw [boxPoint_apply_self]
      have := neg_le_abs (-L / 2); linarith
  · -- derivative at `p`
    have hev : shearProfile L χ β =ᶠ[𝓝 p] fun x : R3 => x 2 + L / 2 := by
      have hc : Continuous fun x : R3 => x 2 + L / 2 := by fun_prop
      have h1 : ∀ᶠ x in 𝓝 p, χ (x 2 + L / 2) = 1 := by
        have h2 : Tendsto (fun x : R3 => x 2 + L / 2) (𝓝 p) (𝓝 0) := by
          have := hc.tendsto p
          rwa [hp2, show -L / 2 + L / 2 = 0 by ring] at this
        exact h2.eventually χ.eventuallyEq_one
      filter_upwards [h1, β.eventuallyEq_one] with x h3 h4
      unfold shearProfile
      rw [h3, h4]; simp
    have hd : HasFDerivAt (fun x : R3 => x 2 + L / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.add_const _
    rw [hΦ, fderiv_bdryShear, hev.fderiv_eq, hd.fderiv]
    simp
  · unfold shearProfile
    rw [β.zero_of_le_dist (by simpa using (not_le.mp hx).le), mul_zero]
  · set u := e.symm x
    have hu : x = u + shearProfile L χ β u • b := (hright x).symm
    have hu2 : x 2 = u 2 := by rw [← hright x]; exact bdryShear_apply_two hb u
    have h1 : u - p = (x - p) - shearProfile L χ β u • b := by rw [hu]; abel
    have h2 : |shearProfile L χ β u| ≤ ‖x - p‖ := by
      refine (abs_shearProfile_le_height u).trans ?_
      have h3 := abs_coord_le_norm (x - p) 2
      simp only [PiLp.sub_apply, hp2, hu2] at h3
      rwa [show u 2 + L / 2 = u 2 - -L / 2 by ring]
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg b]

end Shear

/-! ### Section 3d: the pushed-forward conductivity -/

section Pushforward

/-- The Tartar pushforward `Φ_* A` of a conductivity, with `Ψ = Φ⁻¹`. -/
noncomputable def shearPush (Φ Ψ : R3 → R3) (A : AnisoMatR 3) : AnisoMatR 3 :=
  pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A

theorem isAnisoElliptic_mono {c C c' C' : ℝ} {A : AnisoMatR 3} (hc : c' ≤ c) (hC : C ≤ C')
    (hE : IsAnisoElliptic c C A) : IsAnisoElliptic c' C' A := fun x => by
  refine ⟨(hE x).1, fun v => ?_⟩
  have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hc h0).trans ((hE x).2 v).1,
    ((hE x).2 v).2.trans (mul_le_mul_of_nonneg_right hC h0)⟩

private lemma isAnisoElliptic_le {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A) :
    c ≤ C := by
  have h := (hE 0).2 ![1, 0, 0]
  have h1 := h.1.trans h.2
  simpa [Fin.sum_univ_three] using h1

variable {L : ℝ} {p b : R3} {Φ Ψ : R3 → R3}

private lemma contDiff_jac (hS : IsBdryShear L p b Φ Ψ) (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => clmToMat (fderiv ℝ Φ z) i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hS.smooth.fderiv_right (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ Φ z (EuclideanSpace.single j 1)) :=
    h1.clm_apply contDiff_const
  exact (contDiff_coord i).comp h2

private lemma jac_det_pos (hS : IsBdryShear L p b Φ Ψ) (z : R3) :
    0 < (clmToMat (fderiv ℝ Φ z)).det := by
  rw [clmToMat_det_eq]; exact hS.det_pos z

private lemma contDiff_jac_det_inv (hS : IsBdryShear L p b Φ Ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => (clmToMat (fderiv ℝ Φ z)).det) := by
    simp only [Matrix.det_fin_three]
    have h := contDiff_jac hS
    exact (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
  have h2 : (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹) =
      fun z => ((clmToMat (fderiv ℝ Φ z)).det)⁻¹ := by
    funext z; rw [abs_of_pos (jac_det_pos hS z)]
  rw [h2]
  exact h1.inv fun z => (jac_det_pos hS z).ne'

/-- The pushforward coefficients before composition with `Ψ`, written as finite sums. -/
private lemma pushforwardMatAt_apply (J M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    pushforwardMatAt J M i j =
      ∑ k : Fin 3, ∑ l : Fin 3, (|J.det|⁻¹ * J i l * J j k) * M l k := by
  simp only [pushforwardMatAt, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma contDiff_pushCoeff (hS : IsBdryShear L p b Φ Ψ) (i j k l : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
      clmToMat (fderiv ℝ Φ z) i l * clmToMat (fderiv ℝ Φ z) j k) :=
  ((contDiff_jac_det_inv hS).mul (contDiff_jac hS i l)).mul (contDiff_jac hS j k)

theorem continuous_shearPush (hS : IsBdryShear L p b Φ Ψ) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (i j : Fin 3) :
    Continuous (fun x => shearPush Φ Ψ A x i j) := by
  have h : Continuous fun z => pushforwardMatAt (clmToMat (fderiv ℝ Φ z)) (A z) i j := by
    simp only [pushforwardMatAt_apply]
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (contDiff_pushCoeff hS i j k l).continuous.mul (hA l k)
  exact h.comp hS.smooth_inv.continuous

/-- The pushforward of a smooth conductivity by the boundary shear is smooth. -/
theorem contDiff_shearPush (hS : IsBdryShear L p b Φ Ψ) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => shearPush Φ Ψ A x i j) := by
  have h : ContDiff ℝ (⊤ : ℕ∞)
      fun z => pushforwardMatAt (clmToMat (fderiv ℝ Φ z)) (A z) i j := by
    simp only [pushforwardMatAt_apply]
    exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      (contDiff_pushCoeff hS i j k l).mul (hA l k)
  exact h.comp hS.smooth_inv

/-! #### Global ellipticity -/

private lemma quad_pushforwardMatAt (J M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((pushforwardMatAt J M).mulVec v) =
      |J.det|⁻¹ * dotProduct (Jᵀ.mulVec v) (M.mulVec (Jᵀ.mulVec v)) := by
  unfold pushforwardMatAt
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma fderiv_off (hS : IsBdryShear L p b Φ Ψ) :
    ∃ R : ℝ, ∀ z, z ∉ Metric.closedBall p R → clmToMat (fderiv ℝ Φ z) = 1 := by
  obtain ⟨R, hR⟩ := hS.eq_id_off
  refine ⟨R, fun z hz => ?_⟩
  have h1 : Φ =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    exact hR y hy
  rw [h1.fderiv_eq, fderiv_id]
  ext i j
  simp [clmToMat, Matrix.one_apply]

/-- Uniform two-sided bounds for `v ↦ |det J|⁻¹ |Jᵀ v|²` along a boundary shear. -/
private lemma exists_jac_bounds (hS : IsBdryShear L p b Φ Ψ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧ ∀ (z : R3) (v : Fin 3 → ℝ),
      m * ∑ i, v i ^ 2 ≤ |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
        ∑ i, ((clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v) i ^ 2 ∧
      |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
        ∑ i, ((clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v) i ^ 2 ≤ M * ∑ i, v i ^ 2 := by
  obtain ⟨R, hR⟩ := fderiv_off hS
  let q : R3 × R3 → ℝ := fun w => |(clmToMat (fderiv ℝ Φ w.1)).det|⁻¹ *
    ∑ i, ((clmToMat (fderiv ℝ Φ w.1))ᵀ.mulVec w.2.ofLp) i ^ 2
  have hqc : Continuous q := by
    have h1 := (contDiff_jac_det_inv hS).continuous
    have h2 := fun i j => (contDiff_jac hS i j).continuous
    refine (h1.comp continuous_fst).mul (continuous_finsetSum _ fun i _ => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (continuous_finsetSum _ fun j _ => ((h2 j i).comp continuous_fst).mul
      (((contDiff_coord j (n := 0)).continuous).comp continuous_snd)).pow 2
  have hS0 : IsCompact (Metric.closedBall p R ×ˢ Metric.sphere (0 : R3) 1) :=
    (isCompact_closedBall p R).prod (isCompact_sphere _ _)
  have hpos : ∀ w ∈ Metric.closedBall p R ×ˢ Metric.sphere (0 : R3) 1, 0 < q w := by
    rintro ⟨z, v⟩ ⟨_, hv⟩
    have hd := jac_det_pos hS z
    refine mul_pos (inv_pos.mpr (abs_pos.mpr hd.ne')) ?_
    have hne : (clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v.ofLp ≠ 0 := by
      intro h0
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero
        (by rw [Matrix.det_transpose]; exact hd.ne') h0
      have h2 : v = 0 := by ext i; simpa using congrFun h1 i
      simp [h2] at hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      simpa using sq_pos_of_ne_zero hi⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ w ∈ Metric.closedBall p R ×ˢ Metric.sphere (0 : R3) 1, m ≤ q w := by
    rcases (Metric.closedBall p R ×ˢ Metric.sphere (0 : R3) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨w, hw, hmin⟩ := hS0.exists_isMinOn hne hqc.continuousOn
      exact ⟨q w, hpos w hw, fun y hy => hmin hy⟩
  obtain ⟨M, hM⟩ := hS0.exists_bound_of_continuousOn hqc.continuousOn
  refine ⟨min m 1, max M 1, lt_min hm0 one_pos, min_le_right _ _, le_max_right _ _,
    fun z v => ?_⟩
  by_cases hz : z ∈ Metric.closedBall p R
  · set u : R3 := WithLp.toLp 2 v
    by_cases hu : u = 0
    · have hv : v = 0 := by simpa [u] using hu
      simp [hv, Matrix.mulVec_zero]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnsq : ‖u‖ ^ 2 = ∑ i, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u]
    have hmem : (z, ‖u‖⁻¹ • u) ∈ Metric.closedBall p R ×ˢ Metric.sphere (0 : R3) 1 := by
      refine ⟨hz, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hn.ne']
    have hscale : q (z, ‖u‖⁻¹ • u) * ‖u‖ ^ 2 = |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
        ∑ i, ((clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v) i ^ 2 := by
      have h1 : (‖u‖⁻¹ • u).ofLp = ‖u‖⁻¹ • v := rfl
      simp only [q, h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      field_simp
    rw [← hscale, ← hnsq]
    refine ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hm _ hmem)) (sq_nonneg _),
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    exact ((le_abs_self _).trans (hM _ hmem)).trans (le_max_left _ _)
  · have h0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [hR z hz, Matrix.det_one, abs_one, inv_one, Matrix.transpose_one,
      Matrix.one_mulVec, one_mul]
    exact ⟨mul_le_of_le_one_left h0 (min_le_right _ _), le_mul_of_one_le_left h0 (le_max_right _ _)⟩

/-- The pushforward of a uniformly elliptic field by a boundary shear is uniformly elliptic, and
both fields share a common pair of ellipticity constants. -/
theorem exists_isAnisoElliptic_shearPush (hS : IsBdryShear L p b Φ Ψ) {c C : ℝ} (hc : 0 < c)
    {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A) :
    ∃ c' C' : ℝ, 0 < c' ∧ IsAnisoElliptic c' C' A ∧ IsAnisoElliptic c' C' (shearPush Φ Ψ A) := by
  obtain ⟨m, M, hm, hm1, hM1, hb⟩ := exists_jac_bounds hS
  have hC : 0 < C := hc.trans_le (isAnisoElliptic_le hE)
  refine ⟨c * m, C * M, mul_pos hc hm, isAnisoElliptic_mono (mul_le_of_le_one_right hc.le hm1)
    (le_mul_of_one_le_right hC.le hM1) hE, fun y => ⟨?_, fun v => ?_⟩⟩
  · have h1 := (hE (Ψ y)).1
    unfold shearPush pushforwardAniso pushforwardMatAt
    refine Matrix.IsSymm.smul ?_ _
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h1.eq, Matrix.mul_assoc]
  · unfold shearPush pushforwardAniso
    rw [quad_pushforwardMatAt]
    set J := clmToMat (fderiv ℝ Φ (Ψ y))
    have hJ : 0 ≤ |J.det|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    obtain ⟨h1, h2⟩ := (hE (Ψ y)).2 (Jᵀ.mulVec v)
    obtain ⟨h3, h4⟩ := hb (Ψ y) v
    constructor
    · calc c * m * ∑ i, v i ^ 2 = c * (m * ∑ i, v i ^ 2) := by ring
        _ ≤ c * (|J.det|⁻¹ * ∑ i, (Jᵀ.mulVec v) i ^ 2) := mul_le_mul_of_nonneg_left h3 hc.le
        _ = |J.det|⁻¹ * (c * ∑ i, (Jᵀ.mulVec v) i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hJ
    · calc _ ≤ |J.det|⁻¹ * (C * ∑ i, (Jᵀ.mulVec v) i ^ 2) := mul_le_mul_of_nonneg_left h2 hJ
        _ = C * (|J.det|⁻¹ * ∑ i, (Jᵀ.mulVec v) i ^ 2) := by ring
        _ ≤ C * (M * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left h4 hC.le
        _ = _ := by ring

/-! #### Hölder continuity at the boundary point -/

private lemma exists_box_norm_le (L : ℝ) (p : R3) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ boxSetND b3 L, ‖x - p‖ ≤ D := by
  refine ⟨3 * |L| + ‖p‖ + 1, by positivity, fun x hx => ?_⟩
  rw [mem_box_iff] at hx
  have h1 : ∀ i : Fin 3, ‖x i‖ ≤ |L| := fun i => by
    have := hx i
    have h2 := le_abs_self L
    have h3 := abs_nonneg L
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h2 : ‖x‖ ≤ 3 * |L| := by
    have h3 : ‖x‖ ^ 2 ≤ (3 * |L|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h4 := fun i => pow_le_pow_left₀ (norm_nonneg (x i)) (h1 i) 2
      nlinarith [h4 0, h4 1, h4 2, sq_nonneg |L|]
    exact le_of_sq_le_sq h3 (by positivity)
  linarith [norm_sub_le x p]

private lemma IsHolderAtOnBox.bdd {α : ℝ} (hα : 0 ≤ α) {f : R3 → ℝ}
    (hf : IsHolderAtOnBox L p α f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ boxSetND b3 L, |f x| ≤ B := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, hDb⟩ := exists_box_norm_le L p
  refine ⟨C * D ^ α + |f p|, by positivity, fun x hx => ?_⟩
  have h1 := (h x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hDb x hx) hα) hC)
  have h2 := abs_sub_abs_le_abs_sub (f x) (f p)
  linarith

private lemma IsHolderAtOnBox.mul {α : ℝ} (hα : 0 ≤ α) {f g : R3 → ℝ}
    (hf : IsHolderAtOnBox L p α f) (hg : IsHolderAtOnBox L p α g) :
    IsHolderAtOnBox L p α (fun x => f x * g x) := by
  obtain ⟨B, hB, hBb⟩ := hg.bdd hα
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨C', hC', h'⟩ := hg
  refine ⟨C * B + |f p| * C', by positivity, fun x hx => ?_⟩
  have he : f x * g x - f p * g p = (f x - f p) * g x + f p * (g x - g p) := by ring
  have h0 : 0 ≤ ‖x - p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (h x hx) (hBb x hx) (abs_nonneg _) (mul_nonneg hC h0)
  have h2 := mul_le_mul_of_nonneg_left (h' x hx) (abs_nonneg (f p))
  linarith

private lemma IsHolderAtOnBox.sum {α : ℝ} {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ}
    (hf : ∀ i ∈ s, IsHolderAtOnBox L p α (f i)) :
    IsHolderAtOnBox L p α (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun x _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨C, hC, h⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨C', hC', h'⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + C', by positivity, fun x hx => ?_⟩
    simp only [Finset.sum_insert ha]
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h x hx) (h' x hx))

private lemma isHolderAtOnBox_of_contDiff {α : ℝ} (hα1 : α ≤ 1) {f : R3 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsHolderAtOnBox L p α f := by
  obtain ⟨D, hD, hDb⟩ := exists_box_norm_le L p
  obtain ⟨K, hK⟩ := (isCompact_closedBall p D).exists_bound_of_continuousOn
    ((hf.continuous_fderiv (by simp)).continuousOn)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK p (Metric.mem_closedBall_self hD.le))
  refine ⟨K * D ^ (1 - α), by positivity, fun x hx => ?_⟩
  have h1 : ‖f x - f p‖ ≤ K * ‖x - p‖ :=
    (convex_closedBall p D).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hf.differentiable (by simp)) y) hK (Metric.mem_closedBall_self hD.le)
      (by simpa [dist_eq_norm] using hDb x hx)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rcases (norm_nonneg (x - p)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · calc ‖x - p‖ = ‖x - p‖ ^ (1 - α) * ‖x - p‖ ^ α := by
          rw [← Real.rpow_add h0]; simp
      _ ≤ D ^ (1 - α) * ‖x - p‖ ^ α := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow h0.le (hDb x hx) (by linarith)) (by positivity)

private lemma IsHolderAtOnBox.comp_shear (hS : IsBdryShear L p b Φ Ψ) {α : ℝ} (hα : 0 ≤ α)
    {f : R3 → ℝ} (hf : IsHolderAtOnBox L p α f) : IsHolderAtOnBox L p α (fun x => f (Ψ x)) := by
  obtain ⟨C, hC, h⟩ := hf
  have hp : Ψ p = p := by conv_lhs => rw [← hS.fix_pt, hS.left_inv]
  refine ⟨C * (1 + ‖b‖) ^ α, by positivity, fun x hx => ?_⟩
  have hx' : Ψ x ∈ boxSetND b3 L := by rw [← hS.mem_iff, hS.right_inv]; exact hx
  simp only [hp]
  refine (h _ hx').trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hS.dist_inv_le x) hα) hC

theorem isHolderAtOnBox_shearPush (hS : IsBdryShear L p b Φ Ψ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, IsHolderAtOnBox L p α (fun x => A x i j)) (i j : Fin 3) :
    IsHolderAtOnBox L p α (fun x => shearPush Φ Ψ A x i j) := by
  have h : IsHolderAtOnBox L p α
      fun z => pushforwardMatAt (clmToMat (fderiv ℝ Φ z)) (A z) i j := by
    simp only [pushforwardMatAt_apply]
    exact IsHolderAtOnBox.sum _ fun k _ => IsHolderAtOnBox.sum _ fun l _ =>
      (isHolderAtOnBox_of_contDiff hα1 (contDiff_pushCoeff hS i j k l)).mul hα0 (hA l k)
  exact h.comp_shear hS hα0

/-! #### Values at the boundary point -/

private lemma jac_pt (hS : IsBdryShear L p b Φ Ψ) (i j : Fin 3) :
    clmToMat (fderiv ℝ Φ p) i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + (if j = 2 then b i else 0) := by
  simp only [clmToMat, hS.deriv_pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma shearPush_pt (hS : IsBdryShear L p b Φ Ψ) (A : AnisoMatR 3) :
    shearPush Φ Ψ A p = pushforwardMatAt (clmToMat (fderiv ℝ Φ p)) (A p) := by
  have hp : Ψ p = p := by conv_lhs => rw [← hS.fix_pt, hS.left_inv]
  simp [shearPush, pushforwardAniso, hp]

/-- The boundary cofactor at `p` is unchanged by a boundary shear. -/
theorem bdryCofactor2_shearPush (hS : IsBdryShear L p b Φ Ψ) (hb : b 2 = 0) {A : AnisoMatR 3}
    (hA : (A p).IsSymm) : bdryCofactor2 (shearPush Φ Ψ A) p = bdryCofactor2 A p := by
  unfold bdryCofactor2
  rw [shearPush_pt hS]
  exact bdryCofactorMat_pushforwardMatAt hA (fun i => by simp [jac_pt hS])
    (fun i => by simp [jac_pt hS]) (by simp [jac_pt hS, hb])

/-- The mixed entries at `p` move by `A₂₂ b`. -/
theorem shearPush_mixed (hS : IsBdryShear L p b Φ Ψ) (hb : b 2 = 0) (A : AnisoMatR 3) :
    shearPush Φ Ψ A p 0 2 = A p 0 2 + b 0 * A p 2 2 ∧
    shearPush Φ Ψ A p 1 2 = A p 1 2 + b 1 * A p 2 2 := by
  have hd : (clmToMat (fderiv ℝ Φ p)).det = 1 := by
    rw [Matrix.det_fin_three]; simp [jac_pt hS, hb]
  rw [shearPush_pt hS]
  constructor <;>
    simp [pushforwardMatAt_apply, hd, Fin.sum_univ_three, jac_pt hS, hb]

end Pushforward

/-! ### Section 3e: gauge-free recovery of the boundary cofactor -/

section GaugeFree

/-- The continuous-coefficient weak DtN pairing does not depend on the ellipticity constants. -/
theorem weakAnisoDtNPairing_const_indep {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hE' : IsAnisoElliptic c' C' A) (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc hA hE g h = weakAnisoDtNPairing hL hc' hA hE' g h := by
  rw [← weakAnisoDtNPairingMeas_eq_continuous, ← weakAnisoDtNPairingMeas_eq_continuous]
  exact weakAnisoDtNPairingMeas_const_indep hL hc hc' _ _ g h

private lemma bdryProbeEnergy_const_indep {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hE' : IsAnisoElliptic c' C' A) (x₀ ξ : R2) (s : ℝ) :
    bdryProbeEnergy hL hc hA hE x₀ ξ s = bdryProbeEnergy hL hc' hA hE' x₀ ξ s := by
  unfold bdryProbeEnergy
  rw [weakAnisoDtNPairing_const_indep hL hc hc' hA hE hE',
    weakAnisoDtNPairing_const_indep hL hc hc' hA hE hE']

private lemma bdryProbeEnergy_congr {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₁ A₂ : AnisoMatR 3} {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    (h : HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂) (x₀ ξ : R2) (s : ℝ) :
    bdryProbeEnergy hL hc hA₁ hE₁ x₀ ξ s = bdryProbeEnergy hL hc hA₂ hE₂ x₀ ξ s := by
  have hc2 : ContDiff ℝ 2 (roughWkbCosBdry L (L / 2) x₀ ξ s) :=
    (contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num)
  have hs2 : ContDiff ℝ 2 (roughWkbSinBdry L (L / 2) x₀ ξ s) :=
    (contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num)
  exact congrArg₂ (· + ·) (h _ _ hc2 hc2) (h _ _ hs2 hs2)

private lemma two_le_smooth : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The weak DtN map is unchanged by a boundary shear. -/
theorem hasEqualWeakH1AnisoDtN_shearPush {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {p b : R3}
    {Φ Ψ : R3 → R3} (hS : IsBdryShear L p b Φ Ψ) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    (hE' : IsAnisoElliptic c C (shearPush Φ Ψ A)) :
    HasEqualWeakH1AnisoDtN hL hc (continuous_shearPush hS hA) hA hE' hE := by
  refine hasEqualWeakH1AnisoDtN_pushforward hL hc hA hE (hS.smooth.of_le two_le_smooth)
    (hS.smooth_inv.of_le two_le_smooth) ?_ (fun x _ y _ h => ?_)
    (fun x _ => hS.left_inv x) (fun x _ => hS.right_inv x) (fun x _ => (hS.det_pos x).ne')
    hS.fix_bdry (fun j y hy => ?_) rfl (continuous_shearPush hS hA) hE'
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hS.mem_iff x).mpr hx
    · intro hy
      exact ⟨Ψ y, (hS.mem_iff _).mp (by rwa [hS.right_inv]), hS.right_inv y⟩
  · rw [← hS.left_inv x, h, hS.left_inv]
  · obtain ⟨h1, h2⟩ := hS.fix_bdry j y hy
    constructor
    · conv_lhs => rw [← h1, hS.left_inv]
    · conv_lhs => rw [← h2, hS.left_inv]

/-- **Gauge-free boundary reconstruction.** For any continuous uniformly elliptic conductivity
that is Hölder continuous at the boundary point `p₀ = (x₀, -L/2)`, with no normalization of its
entries at `p₀`, the DtN energies of the oscillating boundary probes of frequency `ξ` converge
to an explicit constant times the square root of the boundary cofactor form at `ξ`. -/
theorem gauge_free_aniso_bdry_cofactor_recon_3D_H1 {L c C α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A x i j))
    {ξ : R2} (hξ : ξ ≠ 0) :
    Tendsto (bdryProbeEnergy hL hc hA hE x₀ ξ) (𝓝[>] 0)
      (𝓝 (roughTanMass * Real.sqrt (bdryCofactorQuad A (pt3 x₀ (-L / 2)) ξ))) := by
  set p := pt3 x₀ (-L / 2)
  have h22 := elliptic_apply_two_pos hc hE p
  set b : R3 := !₂[-(A p 0 2 / A p 2 2), -(A p 1 2 / A p 2 2), 0] with hb
  have hb2 : b 2 = 0 := by simp [hb]
  obtain ⟨Φ, Ψ, hS⟩ := exists_isBdryShear hL hx0 hx1 hb2
  obtain ⟨c', C', hc', hE1, hE2⟩ := exists_isAnisoElliptic_shearPush hS hc hE
  obtain ⟨hm0, hm1⟩ := shearPush_mixed hS hb2 A
  have h02 : shearPush Φ Ψ A p 0 2 = 0 := by
    have h : b 0 = -(A p 0 2 / A p 2 2) := by simp [hb]
    rw [hm0, h]; change A p 0 2 + _ * A p 2 2 = 0; field_simp; ring
  have h12 : shearPush Φ Ψ A p 1 2 = 0 := by
    have h : b 1 = -(A p 1 2 / A p 2 2) := by simp [hb]
    rw [hm1, h]; change A p 1 2 + _ * A p 2 2 = 0; field_simp; ring
  have hlim := tendsto_bdryProbeEnergy_of_mixed_zero hL hc' hα0 hα1 (continuous_shearPush hS hA)
    hE2 hx0 hx1 (isHolderAtOnBox_shearPush hS hα0.le hα1 hhol) h02 h12 hξ
  have hq : bdryCofactorQuad (shearPush Φ Ψ A) p ξ = bdryCofactorQuad A p ξ := by
    unfold bdryCofactorQuad
    rw [bdryCofactor2_shearPush hS hb2 (hE p).1]
  rw [hq] at hlim
  refine hlim.congr fun s => ?_
  rw [bdryProbeEnergy_congr hL hc' (hasEqualWeakH1AnisoDtN_shearPush hL hc' hS hA hE1 hE2),
    bdryProbeEnergy_const_indep hL hc' hc hA hE1 hE]

/-- The boundary cofactor form of an elliptic conductivity is positive definite. -/
theorem bdryCofactorQuad_pos {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (p : R3) {ξ : R2} (hξ : ξ ≠ 0) :
    0 < bdryCofactorQuad A p ξ := by
  have h22 := elliptic_apply_two_pos hc hE p
  set w := -((A p 0 2 * ξ 0 + A p 1 2 * ξ 1) / A p 2 2) with hw
  have h := elliptic_quad_pos hc hE p (v := ![ξ 0, ξ 1, w]) (fun h => hξ (by
    ext j
    fin_cases j
    · simpa using congrFun h 0
    · simpa using congrFun h 1))
  have he : bdryCofactorQuad A p ξ =
      A p 2 2 * dotProduct ![ξ 0, ξ 1, w] ((A p).mulVec ![ξ 0, ξ 1, w]) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, elliptic_symm hE p 0 1, elliptic_symm hE p 0 2,
      elliptic_symm hE p 1 2, hw, bdryCofactorQuad, bdryCofactor2, bdryCofactorMat,
      Matrix.of_apply]
    field_simp
    ring
  rw [he]
  exact mul_pos h22 h

/-- A symmetric boundary cofactor is determined by its quadratic form. -/
private lemma bdryCofactor2_eq_of_quad {A₁ A₂ : AnisoMatR 3} {p : R3}
    (h : ∀ ξ : R2, ξ ≠ 0 → bdryCofactorQuad A₁ p ξ = bdryCofactorQuad A₂ p ξ) :
    bdryCofactor2 A₁ p = bdryCofactor2 A₂ p := by
  have h1 := h !₂[1, 0] (fun h => by simpa using congrArg (fun v : R2 => v 0) h)
  have h2 := h !₂[0, 1] (fun h => by simpa using congrArg (fun v : R2 => v 1) h)
  have h3 := h !₂[1, 1] (fun h => by simpa using congrArg (fun v : R2 => v 0) h)
  simp only [bdryCofactorQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one, mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h1 h2 h3
  have h4 : bdryCofactor2 A₁ p 0 1 = bdryCofactor2 A₂ p 0 1 := by linarith
  have hs : ∀ A : AnisoMatR 3, bdryCofactor2 A p 1 0 = bdryCofactor2 A p 0 1 := fun A => by
    simp [bdryCofactor2, bdryCofactorMat]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h4
  · change bdryCofactor2 A₁ p 1 0 = bdryCofactor2 A₂ p 1 0
    rw [hs, hs, h4]
  · exact h2

/-- **Gauge-free boundary determination.** Two continuous uniformly elliptic conductivities on
the cube, Hölder continuous at a point `p₀` of the open bottom face and with equal weak `H¹` DtN
maps, have the same boundary cofactor `A₂₂ A_T - A_{T2} A_{2T}` at `p₀`. Neither the mixed entries
nor the tangential determinant is normalized. -/
theorem gauge_free_aniso_bdry_cofactor_determination_3D_H1 {L c C α : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol₁ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₁ x i j))
    (hhol₂ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₂ x i j))
    (hDtN : HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂) :
    bdryCofactor2 A₁ (pt3 x₀ (-L / 2)) = bdryCofactor2 A₂ (pt3 x₀ (-L / 2)) := by
  refine bdryCofactor2_eq_of_quad fun ξ hξ => ?_
  have h1 := gauge_free_aniso_bdry_cofactor_recon_3D_H1 hL hc hα0 hα1 hA₁ hE₁ hx0 hx1 hhol₁ hξ
  have h2 := gauge_free_aniso_bdry_cofactor_recon_3D_H1 hL hc hα0 hα1 hA₂ hE₂ hx0 hx1 hhol₂ hξ
  have h3 := tendsto_nhds_unique
    (h1.congr fun s => bdryProbeEnergy_congr hL hc hDtN x₀ ξ s) h2
  have h4 := mul_left_cancel₀ roughTanMass_pos.ne' h3
  exact (Real.sqrt_inj (bdryCofactorQuad_pos hc hE₁ _ hξ).le
    (bdryCofactorQuad_pos hc hE₂ _ hξ).le).mp h4

/-- Metric form of `gauge_free_aniso_bdry_cofactor_determination_3D_H1`: the tangential block of
the metric `(det A) A⁻¹` at the boundary point is determined by the weak DtN map. -/
theorem gauge_free_aniso_bdry_metric_determination_3D_H1 {L c C α : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol₁ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₁ x i j))
    (hhol₂ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₂ x i j))
    (hDtN : HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂) :
    metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 0 0 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 0 0 ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 0 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 0 1 ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 1 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 1 1 := by
  have hdet : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c C A → ∀ p, (A p).det ≠ 0 := by
    intro A hE p h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have := elliptic_quad_pos hc hE p hv
    simp [hv0] at this
  exact (bdryCofactorMat_eq_iff_metric (hE₁ _).1 (hE₂ _).1 (hdet hE₁ _) (hdet hE₂ _)).mp
    (gauge_free_aniso_bdry_cofactor_determination_3D_H1 hL hc hα0 hα1 hA₁ hA₂ hE₁ hE₂ hx0 hx1
      hhol₁ hhol₂ hDtN)

end GaugeFree

/-! ### Section 4: witnesses and capstone -/

section Witness

/-- **The boundary value itself is not determined.** Every continuous uniformly elliptic
conductivity has a companion with the same weak DtN map and the same boundary cofactor at
`p₀ = (x₀, -L/2)` but a different value there, smooth whenever the original one is. The boundary
cofactor in `gauge_free_aniso_bdry_cofactor_determination_3D_H1` therefore cannot be replaced by
the full matrix `A p₀`. -/
theorem gauge_orbit_bdry_value_nonuniqueness_3D_H1 {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2) :
    ∃ (c' C' : ℝ) (hc' : 0 < c') (B : AnisoMatR 3)
      (hB : ∀ i j : Fin 3, Continuous (fun x => B x i j))
      (hEB : IsAnisoElliptic c' C' B) (hEA : IsAnisoElliptic c' C' A),
      HasEqualWeakH1AnisoDtN hL hc' hB hA hEB hEA ∧
      B (pt3 x₀ (-L / 2)) ≠ A (pt3 x₀ (-L / 2)) ∧
      bdryCofactor2 B (pt3 x₀ (-L / 2)) = bdryCofactor2 A (pt3 x₀ (-L / 2)) ∧
      ((∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) →
        ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j)) := by
  have hb2 : (!₂[1, 0, 0] : R3) 2 = 0 := by simp
  obtain ⟨Φ, Ψ, hS⟩ := exists_isBdryShear hL hx0 hx1 hb2
  obtain ⟨c', C', hc', hE1, hE2⟩ := exists_isAnisoElliptic_shearPush hS hc hE
  refine ⟨c', C', hc', shearPush Φ Ψ A, continuous_shearPush hS hA, hE2, hE1,
    hasEqualWeakH1AnisoDtN_shearPush hL hc' hS hA hE1 hE2, fun h => ?_,
    bdryCofactor2_shearPush hS hb2 (hE _).1, contDiff_shearPush hS⟩
  have h1 := (shearPush_mixed hS hb2 A).1
  rw [h] at h1
  have h2 := elliptic_apply_two_pos hc hE (pt3 x₀ (-L / 2))
  have h3 : (!₂[1, 0, 0] : R3) 0 = 1 := by simp
  rw [h3, one_mul] at h1
  exact h2.ne' (by linarith)

/-- A constant conductivity with nonzero mixed entries and tangential determinant `2`. -/
def tiltedMat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 1; 1, 1, 3]

/-- The tilted conductivity satisfies every hypothesis of the gauge-free boundary theorems while
violating both normalizations `A_{T2} = 0` and `det A_T = 1`. -/
theorem tiltedMat_witness :
    IsAnisoElliptic (1 / 4) 6 (fun _ : R3 => tiltedMat) ∧
      (∀ i j : Fin 3, Continuous (fun _ : R3 => tiltedMat i j)) ∧
      (∀ (L α : ℝ) (p : R3) (i j : Fin 3), IsHolderAtOnBox L p α (fun _ => tiltedMat i j)) ∧
      tiltedMat 0 2 ≠ 0 ∧ tiltedMat 1 2 ≠ 0 ∧
      tiltedMat 0 0 * tiltedMat 1 1 - tiltedMat 0 1 ^ 2 ≠ 1 ∧
      bdryCofactorMat tiltedMat = !![5, -1; -1, 2] := by
  refine ⟨fun x => ⟨?_, fun v => ?_⟩, fun _ _ => continuous_const,
    fun L α p i j => ⟨0, le_rfl, fun x _ => by simp⟩, by simp [tiltedMat], by simp [tiltedMat],
    by norm_num [tiltedMat], ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltedMat, Matrix.transpose_apply]
  · simp only [tiltedMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 2), sq_nonneg (v 1 + 2 * v 2),
        sq_nonneg (v 1 + v 2), sq_nonneg (3 * v 1 + 4 * v 2), sq_nonneg (v 0 * 7 + 4 * v 2)]
    · nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 1 - v 2), sq_nonneg (v 0), sq_nonneg (v 1)]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bdryCofactorMat, tiltedMat]

end Witness

/-! ### Capstone -/

open MathlibExt.Analysis.IntegralGeometry.TensorTomography3D in
/-- **Capstone.** (1) The nonlinear weak `H¹` DtN pairing is differentiable at every measurable
uniformly elliptic background, with the Alessandrini energy as derivative. (2) First-order
agreement at the identity forces a bounded measurable perturbation to be an infinitesimal
diffeomorphism gauge at every nonzero frequency. (3) The boundary cofactor form is an explicit
limit of DtN energies, without any normalization of the conductivity at the boundary point.
(4) Equal weak DtN maps force equal boundary cofactors. (5) The full boundary value is not
determined. (6) A concrete conductivity violates both classical normalizations and satisfies all
hypotheses of (3) and (4). -/
theorem smooth_anisotropic_frechet_and_gauge_bdry_3D_capstone :
    (∀ {L c C M : ℝ} (hL : 0 < L) (hc : 0 < c) {A₀ H : AnisoMatR 3}
      (hE : IsMeasurableAnisoElliptic L c C A₀), 0 ≤ M → IsBddSymmPert L M H →
      ∀ g h : H1Box3 L,
        HasDerivAt (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h)
          (h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
            (weakAnisoDirichletLiftMeas hL hc hE g)) 0) ∧
    (∀ {L M : ℝ} (hL : 0 < L), 0 ≤ M → ∀ {H : AnisoMatR 3}, IsBddSymmPert L M H →
      (∀ x, (H x).IsSymm) → (∀ x, x ∉ boxSetND b3 L → H x = 0) →
      DtNFirstOrderVanishes L hL H → ∀ {ξ : R3}, ξ ≠ 0 →
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
        saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
        ∃ w : Fin 3 → ℂ,
          (fun idx => 𝓕 (fun x => matToTensor H x idx) ξ) = fourierAnisoGauge ξ w) ∧
    (∀ {L c C α : ℝ} (hL : 0 < L) (hc : 0 < c), 0 < α → α ≤ 1 → ∀ {A : AnisoMatR 3}
      (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
      {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A x i j)) →
      ∀ {ξ : R2}, ξ ≠ 0 →
        Tendsto (bdryProbeEnergy hL hc hA hE x₀ ξ) (𝓝[>] 0)
          (𝓝 (roughTanMass * Real.sqrt (bdryCofactorQuad A (pt3 x₀ (-L / 2)) ξ)))) ∧
    (∀ {L c C α : ℝ} (hL : 0 < L) (hc : 0 < c), 0 < α → α ≤ 1 → ∀ {A₁ A₂ : AnisoMatR 3}
      (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
      (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
      (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
      {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₁ x i j)) →
      (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₂ x i j)) →
      HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂ →
        bdryCofactor2 A₁ (pt3 x₀ (-L / 2)) = bdryCofactor2 A₂ (pt3 x₀ (-L / 2))) ∧
    (∀ {L c C : ℝ} (hL : 0 < L), 0 < c → ∀ {A : AnisoMatR 3}
      (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)), IsAnisoElliptic c C A →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      ∃ (c' C' : ℝ) (hc' : 0 < c') (B : AnisoMatR 3)
        (hB : ∀ i j : Fin 3, Continuous (fun x => B x i j))
        (hEB : IsAnisoElliptic c' C' B) (hEA : IsAnisoElliptic c' C' A),
        HasEqualWeakH1AnisoDtN hL hc' hB hA hEB hEA ∧
        B (pt3 x₀ (-L / 2)) ≠ A (pt3 x₀ (-L / 2)) ∧
        bdryCofactor2 B (pt3 x₀ (-L / 2)) = bdryCofactor2 A (pt3 x₀ (-L / 2))) ∧
    (IsAnisoElliptic (1 / 4) 6 (fun _ : R3 => tiltedMat) ∧ tiltedMat 0 2 ≠ 0 ∧
      tiltedMat 1 2 ≠ 0 ∧ tiltedMat 0 0 * tiltedMat 1 1 - tiltedMat 0 1 ^ 2 ≠ 1) :=
  ⟨fun hL hc _ _ hE hM hH g h => hasDerivAt_dtnPairing hL hc hE hM hH g h,
   fun hL hM _ hH hsym hsupp hfirst _ hξ =>
     nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1 hL hM hH hsym hsupp hfirst hξ,
   fun hL hc hα0 hα1 _ hA hE _ hx0 hx1 hhol _ hξ =>
     gauge_free_aniso_bdry_cofactor_recon_3D_H1 hL hc hα0 hα1 hA hE hx0 hx1 hhol hξ,
   fun hL hc hα0 hα1 _ _ hA₁ hA₂ hE₁ hE₂ _ hx0 hx1 h₁ h₂ hD =>
     gauge_free_aniso_bdry_cofactor_determination_3D_H1 hL hc hα0 hα1 hA₁ hA₂ hE₁ hE₂ hx0 hx1
       h₁ h₂ hD,
   fun hL hc _ hA hE _ hx0 hx1 => by
     obtain ⟨c', C', hc', B, hB, hEB, hEA, h1, h2, h3, -⟩ :=
       gauge_orbit_bdry_value_nonuniqueness_3D_H1 hL hc hA hE hx0 hx1
     exact ⟨c', C', hc', B, hB, hEB, hEA, h1, h2, h3⟩,
   ⟨tiltedMat_witness.1, tiltedMat_witness.2.2.2.1, tiltedMat_witness.2.2.2.2.1,
     tiltedMat_witness.2.2.2.2.2.1⟩⟩

end MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
