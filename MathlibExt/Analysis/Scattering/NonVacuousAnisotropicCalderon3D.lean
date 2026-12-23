/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-!
# Non-Vacuous Sobolev `H¹(Q_L)` 3D Anisotropic Calderón Recovery & Stability (AH52)

Reformulates and proves all 3D anisotropic Calderón boundary-determination, global real-analytic
uniqueness (including up to boundary-fixing diffeomorphism), Kohn–Vogelius piecewise analytic
jump recovery, and explicit Lipschitz / Hölder rough boundary stability theorems in the
**non-vacuous Hilbert Sobolev space `H¹(Q_L)` with weak conormal DtN pairing**
(`HasEqualWeakH1AnisoDtN` from `BoxSobolevH1DtN3D`, AH51).

Every `ContDiff ℝ 2 u` assumption on Dirichlet solutions on the cube `Q_L` is completely removed:
Dirichlet lifts `u_g ∈ g + H¹₀(Q_L)` are proved unconditionally via Lax–Milgram for every `H¹(Q_L)`
boundary datum `g` (including smooth corner traces `g(x) = ‖x - (L/2, L/2, L/2)‖²` that have no
globally `C²` solution on the cube), and `HasEqualWeakH1AnisoDtN` is proved non-vacuous both
trivially (`A₁ = A₂`) and nontrivially (`A₁ = Φ_* A₂` for any `C²` boundary-fixing diffeomorphism).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D (greenHarmonic3D)

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

private lemma eq_of_norm_sub_le_mul_s {a b : ℂ} {s_max C : ℝ} (hs : 0 < s_max) (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 < s → s ≤ s_max → ‖a - b‖ ≤ C * s) : a = b := by
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hne
  set s : ℝ := min s_max (‖a - b‖ / (2 * (C + 1)))
  have hs_pos : 0 < s := lt_min hs (by positivity)
  have hle := h s hs_pos (min_le_left _ _)
  have hs_le : s ≤ ‖a - b‖ / (2 * (C + 1)) := min_le_right _ _
  have hCs : C * s ≤ C * (‖a - b‖ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs_le hC
  have hlt : C * (‖a - b‖ / (2 * (C + 1))) < ‖a - b‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
    nlinarith
  linarith

private lemma roughBdryAsympC_le_uniform {L r₀ c_min C_max L_A ρ ξn : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hc_min : 0 < c_min) (hC : c_min ≤ C_max) (hLA : 0 ≤ L_A)
    (hξ0 : 0 ≤ ξn) (hξ : ξn ≤ Real.sqrt 2)
    (hρ_lo : Real.sqrt (c_min / C_max) ≤ ρ) (hρ_hi : ρ ≤ Real.sqrt (2 * C_max / c_min)) :
    roughBdryAsympC L r₀ c_min C_max L_A ρ ξn ≤ roughBdryUniformC L r₀ c_min C_max L_A := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hC
  set ρ_lo := Real.sqrt (c_min / C_max)
  set ρ_hi := Real.sqrt (2 * C_max / c_min)
  have hρlo_pos : 0 < ρ_lo := Real.sqrt_pos.mpr (div_pos hc_min hC_pos)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρlo_pos hρ_lo
  have hρhi_pos : 0 < ρ_hi := lt_of_lt_of_le hρ_pos hρ_hi
  have hG_le : roughGradSupC r₀ ρ ξn ≤ roughGradSupC r₀ ρ_hi (Real.sqrt 2) := by
    unfold roughGradSupC
    have h1 : ρ ^ 2 ≤ ρ_hi ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_hi 2
    have h2 : ξn ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hξ0 hξ 2
    have h3 : 2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2 + ξn ^ 2 ≤
        2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ_hi ^ 2 + (Real.sqrt 2) ^ 2 := by linarith
    have h4 : (105 / 16 : ℝ) ^ 2 * 2 + (35 / 32 : ℝ) ^ 2 *
        (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2 + ξn ^ 2) ≤
        (105 / 16 : ℝ) ^ 2 * 2 + (35 / 32 : ℝ) ^ 2 *
        (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ_hi ^ 2 + (Real.sqrt 2) ^ 2) := by nlinarith only [h3]
    nlinarith only [h4]
  have hC_const : roughConstErrC r₀ C_max ρ ≤
      roughTanMass * C_max / (2 * r₀) +
        4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ_lo +
        192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2) /
          (ρ_lo ^ 4 * r₀ ^ 3) := by
    unfold roughConstErrC
    have ht2 : 4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ ≤
        4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ_lo :=
      div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo
    have hnum : 20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2 ≤
        20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2 := by
      have h1 : 9 * ρ / r₀ ≤ 9 * ρ_hi / r₀ := div_le_div_of_nonneg_right (by linarith) hr₀.le
      have h2 : ρ ^ 2 ≤ ρ_hi ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_hi 2
      linarith
    have hden : ρ_lo ^ 4 * r₀ ^ 3 ≤ ρ ^ 4 * r₀ ^ 3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρlo_pos.le hρ_lo 4) (by positivity)
    have ht3 : 192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) /
          (ρ ^ 4 * r₀ ^ 3) ≤
        192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2) /
          (ρ_lo ^ 4 * r₀ ^ 3) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
        (by positivity) hden
    linarith
  have hC_he : roughHolderEnergyC r₀ ρ ξn ≤
      12 * roughGradSupC r₀ ρ_hi (Real.sqrt 2) * (3 / ρ_lo + 1 / (2 * ρ_lo ^ 2)) := by
    unfold roughHolderEnergyC
    have hf : 3 / ρ + 1 / (2 * ρ ^ 2) ≤ 3 / ρ_lo + 1 / (2 * ρ_lo ^ 2) :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo)
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by have := pow_le_pow_left₀ hρlo_pos.le hρ_lo 2; linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hG_le (by positivity)) hf (by positivity)
      (mul_nonneg (by positivity) (roughGradSupC_nonneg r₀ ρ_hi (Real.sqrt 2)))
  have hC_hb : roughHolderBilinC r₀ ρ ξn ≤
      Real.sqrt (36 * roughGradSupC r₀ ρ_hi (Real.sqrt 2) * (12 / ρ_lo + 1 / ρ_lo ^ 3)) := by
    unfold roughHolderBilinC
    apply Real.sqrt_le_sqrt
    have hf : 12 / ρ + 1 / ρ ^ 3 ≤ 12 / ρ_lo + 1 / ρ_lo ^ 3 :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo)
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hρlo_pos.le hρ_lo 3))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hG_le (by positivity)) hf (by positivity)
      (mul_nonneg (by positivity) (roughGradSupC_nonneg r₀ ρ_hi (Real.sqrt 2)))
  have hC_pde : roughPdeHinvC L r₀ C_max ρ ξn ≤
      (Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) +
        (L / Real.sqrt 12) * (2 * Real.sqrt L) *
          (240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) +
            96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3)) := by
    unfold roughPdeHinvC
    have hxi : 150 + 60 * ξn ≤ 150 + 60 * Real.sqrt 2 := by linarith
    have hs1 : Real.sqrt (2 / ρ) / ρ ≤ Real.sqrt (2 / ρ_lo) / ρ_lo :=
      div_le_div₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo))
        hρlo_pos hρ_lo
    have ht1 : (Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ξn) ≤
        (Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs1 hC_pos.le) hxi (by positivity) (by positivity)
    have ht2a : 240 * C_max * (150 + 60 * ξn) / (ρ ^ 4 * r₀ ^ 4) ≤
        240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxi (by positivity)) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρlo_pos.le hρ_lo 4) (by positivity))
    have ht2b : 96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3) ≤
        96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hr₀.le)) (by positivity))
        (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρlo_pos.le hρ_lo 3) (by positivity))
    exact add_le_add ht1 (mul_le_mul_of_nonneg_left (add_le_add ht2a ht2b) (by positivity))
  unfold roughBdryAsympC roughBdryUniformC
  dsimp only
  have hsq : (roughHolderBilinC r₀ ρ ξn * L_A + roughPdeHinvC L r₀ C_max ρ ξn) ^ 2 ≤
      (Real.sqrt (36 * roughGradSupC r₀ ρ_hi (Real.sqrt 2) * (12 / ρ_lo + 1 / ρ_lo ^ 3)) * L_A +
        ((Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) +
          (L / Real.sqrt 12) * (2 * Real.sqrt L) *
            (240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) +
              96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3)))) ^ 2 :=
    pow_le_pow_left₀
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hLA)
        (roughPdeHinvC_nonneg hL hr₀ hC_pos.le hρ_pos hξ0))
      (add_le_add (mul_le_mul_of_nonneg_right hC_hb hLA) hC_pde) 2
  exact add_le_add (add_le_add hC_const (mul_le_mul_of_nonneg_right hC_he hLA))
    (mul_le_mul_of_nonneg_left hsq (by positivity))

/-! ## Section 1: Non-Vacuous Rough `C^{0,α}` 3D Anisotropic Boundary Recovery & Stability -/

/-- **Non-Vacuous `H¹(Q_L)` Rough `C^{0,α}` Boundary Energy Asymptotic (No Smoothness on `u, A`):**
For EVERY continuous uniformly elliptic `A` that is `C^{0,α}` at `p₀ = (x₀, -L/2)` in boundary
normal gauge, the proved weak `H¹(Q_L)` conormal DtN quadratic form on the smooth boundary pair
`(roughWkbCosBdry, roughWkbSinBdry)` satisfies the exact closed-form asymptotic
`|⟨Λ_A g_c, g_c⟩ + ⟨Λ_A g_s, g_s⟩ - roughTanMass * √(A_{22}(p₀) Q₀)| ≤ C * (s^α + s)`! -/
theorem rough_holder_aniso_bdry_energy_asymp_3D_H1 {L r₀ s α c_min C_max L_A : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hr₀L : r₀ < L) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hA_ell : IsAnisoElliptic c_min C_max A)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (hBNG : A (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A (pt3 x₀ (-L / 2)) 1 2 = 0)
    (hA_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A x i j - A (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    {ρ : ℝ} (hρ : 0 < ρ)
    (heik : A (pt3 x₀ (-L / 2)) 2 2 * ρ ^ 2 =
      A (pt3 x₀ (-L / 2)) 0 0 * ξ 0 ^ 2 +
      2 * A (pt3 x₀ (-L / 2)) 0 1 * ξ 0 * ξ 1 +
      A (pt3 x₀ (-L / 2)) 1 1 * ξ 1 ^ 2) :
    let p₀ := pt3 x₀ (-L / 2)
    let Q₀ := A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2
    let gc := embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
      ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))
    let gs := embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
      ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num))
    |weakAnisoDtNPairing hL hc_min hA_cont hA_ell gc gc +
        weakAnisoDtNPairing hL hc_min hA_cont hA_ell gs gs -
      roughTanMass * Real.sqrt (A p₀ 2 2 * Q₀)| ≤
      roughBdryAsympC L r₀ c_min C_max L_A ρ ‖ξ‖ * (s ^ α + s) := by
  intro p₀ Q₀ gc gs
  let wc := roughWkbCos L r₀ x₀ ξ s ρ
  let ws := roughWkbSin L r₀ x₀ ξ s ρ
  set Wc : H1Box3 L := embH1 L hL wc ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num))
  set Ws : H1Box3 L := embH1 L hL ws ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num))
  obtain ⟨htr_wc, htr_ws⟩ := roughWkb_bdry_trace_indep hL hr₀ hr₀L hs hx0 hx1 (ξ := ξ) (ρ := ρ)
  have htr_c : Wc - gc ∈ H10Box3 L hL :=
    embH1_sub_mem_H10Box3_of_sameBdryTrace hL (contDiff_roughWkbCos L r₀ x₀ ξ s ρ)
      (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
      (fun j y hy => ⟨(htr_wc j y hy).1, (htr_wc j y hy).2⟩)
  have htr_s : Ws - gs ∈ H10Box3 L hL :=
    embH1_sub_mem_H10Box3_of_sameBdryTrace hL (contDiff_roughWkbSin L r₀ x₀ ξ s ρ)
      (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
      (fun j y hy => ⟨(htr_ws j y hy).1, (htr_ws j y hy).2⟩)
  set uc : H1Box3 L := weakAnisoDirichletLift hL hc_min hA_cont hA_ell gc
  set us : H1Box3 L := weakAnisoDirichletLift hL hc_min hA_cont hA_ell gs
  obtain ⟨hgap_c, hwe_c⟩ := weak_aniso_dirichlet_energy_gap_H1 hL hc_min hA_cont hA_ell htr_c
  obtain ⟨hgap_s, hwe_s⟩ := weak_aniso_dirichlet_energy_gap_H1 hL hc_min hA_cont hA_ell htr_s
  have hec_mem : Wc - uc ∈ H10Box3 L hL := by
    have : Wc - uc = (Wc - gc) - (uc - gc) := by abel
    rw [this]
    exact (H10Box3 L hL).sub_mem htr_c (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hA_ell gc)
  have hes_mem : Ws - us ∈ H10Box3 L hL := by
    have : Ws - us = (Ws - gs) - (us - gs) := by abel
    rw [this]
    exact (H10Box3 L hL).sub_mem htr_s (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hA_ell gs)
  have hE0 : IsAnisoElliptic c_min C_max (fun _ => A p₀) := fun _ => hA_ell p₀
  have hcont0 : ∀ i j : Fin 3, Continuous (fun _ : R3 => A p₀ i j) := fun _ _ => continuous_const
  -- Helper: bound h1AnisoBilin L A e e ≤ (1 / c_min) * (C_H' L_A s^α + C_P s)² for e ∈ H¹₀(Q_L)
  have hgap_bound : ∀ (W e : H1Box3 L),
      h1AnisoBilin L A e e = h1AnisoBilin L A W e →
      |h1AnisoBilin L (fun x => A x - A p₀) W e| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * Real.sqrt (h1GradNormSq L e) →
      |h1AnisoBilin L (fun _ => A p₀) W e| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * Real.sqrt (h1GradNormSq L e) →
      0 ≤ h1AnisoBilin L A e e ∧
      h1AnisoBilin L A e e ≤
        (1 / c_min) * (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α +
          roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s) ^ 2 := by
    intro W e heq_we hbh hbp
    set G := Real.sqrt (h1GradNormSq L e)
    have hcoer : c_min * G ^ 2 ≤ h1AnisoBilin L A e e := by
      have hG2 : G ^ 2 = h1GradNormSq L e := Real.sq_sqrt (sq_nonneg _)
      rw [hG2]
      exact h1AnisoBilin_ge_elliptic hc_min hA_cont hA_ell e
    have hnn : 0 ≤ h1AnisoBilin L A e e := le_trans (by positivity) hcoer
    have hsplit : h1AnisoBilin L A W e =
        h1AnisoBilin L (fun x => A x - A p₀) W e + h1AnisoBilin L (fun _ => A p₀) W e := by
      have hsub := h1AnisoBilin_sub_mat hc_min hA_cont hcont0 hA_ell hE0 W e
      linarith
    set B := roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α + roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s
    have hB_nn : 0 ≤ B := by
      have hC_nn : 0 ≤ C_max := by
        have h1 := ((hA_ell p₀).2 ![0, 0, 1]).1; have h2 := ((hA_ell p₀).2 ![0, 0, 1]).2
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
      have h1 := roughPdeHinvC_nonneg hL hr₀ hC_nn hρ (norm_nonneg ξ)
      dsimp only [B]; unfold roughHolderBilinC; positivity
    have hEe_le : h1AnisoBilin L A e e ≤ B * G := by
      rw [heq_we, hsplit]
      have h1 := (abs_add_le _ _).trans (add_le_add hbh hbp)
      exact (le_abs_self _).trans (h1.trans_eq (by dsimp only [B]; ring))
    have hG_le : c_min * G ≤ B := by
      by_cases hG0 : G = 0
      · rw [hG0, mul_zero]; exact hB_nn
      · have hGp : 0 < G := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hG0)
        nlinarith [hcoer, hEe_le]
    have hfinal : h1AnisoBilin L A e e ≤ (1 / c_min) * B ^ 2 := by
      calc h1AnisoBilin L A e e ≤ B * G := hEe_le
        _ ≤ B * (B / c_min) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hc_min).mpr (by linarith)) hB_nn
        _ = (1 / c_min) * B ^ 2 := by ring
    exact ⟨hnn, hfinal⟩
  have hbh_c := (roughWkb_holder_bilin_err_H10 (ξ := ξ) (wc := Wc) (ws := Ws)
    hL hr₀ hs hs1 hα0 hα1 hc_min hLA hρ hA_cont hA_ell hx0 hx1 hA_hol rfl rfl hec_mem).1
  have hbh_s := (roughWkb_holder_bilin_err_H10 (ξ := ξ) (wc := Wc) (ws := Ws)
    hL hr₀ hs hs1 hα0 hα1 hc_min hLA hρ hA_cont hA_ell hx0 hx1 hA_hol rfl rfl hes_mem).2
  have hbp_c := (roughWkb_const_pde_Hinv_bound_H10 (ξ := ξ) (wc := Wc) (ws := Ws)
    hL hr₀ hs hs1 hc_min hρ (hA_ell p₀).1 (hA_ell p₀).2 hBNG.1 hBNG.2 hx0 hx1 heik rfl rfl
    hec_mem).1
  have hbp_s := (roughWkb_const_pde_Hinv_bound_H10 (ξ := ξ) (wc := Wc) (ws := Ws)
    hL hr₀ hs hs1 hc_min hρ (hA_ell p₀).1 (hA_ell p₀).2 hBNG.1 hBNG.2 hx0 hx1 heik rfl rfl
    hes_mem).2
  obtain ⟨hgc_nn, hgc_le⟩ := hgap_bound Wc (Wc - uc) hwe_c hbh_c hbp_c
  obtain ⟨hgs_nn, hgs_le⟩ := hgap_bound Ws (Ws - us) hwe_s hbh_s hbp_s
  have hconst := roughWkbPair_const_energy_asymp hL hr₀ hr₀L hs hs1 hc_min (hA_ell p₀).1
    (hA_ell p₀).2 hBNG.1 hBNG.2 hx0 hx1 hρ heik
  have hhol := roughWkbPair_holder_energy_err (ξ := ξ) hL hr₀ hs hs1 hα0 hα1 hLA hρ hA_cont
    (fun x => (hA_ell x).1) hx0 hx1 hA_hol
  have hWc_eq : h1AnisoBilin L A Wc Wc = anisoWeakBilin L A wc wc :=
    h1AnisoBilin_embH1 hL A _ _
  have hWs_eq : h1AnisoBilin L A Ws Ws = anisoWeakBilin L A ws ws :=
    h1AnisoBilin_embH1 hL A _ _
  have hrearr : weakAnisoDtNPairing hL hc_min hA_cont hA_ell gc gc +
      weakAnisoDtNPairing hL hc_min hA_cont hA_ell gs gs -
      roughTanMass * Real.sqrt (A p₀ 2 2 * Q₀) =
      (anisoWeakBilin L (fun _ => A p₀) wc wc + anisoWeakBilin L (fun _ => A p₀) ws ws -
        roughTanMass * Real.sqrt (A p₀ 2 2 * Q₀)) +
      ((anisoWeakBilin L A wc wc + anisoWeakBilin L A ws ws) -
        (anisoWeakBilin L (fun _ => A p₀) wc wc + anisoWeakBilin L (fun _ => A p₀) ws ws)) -
      (h1AnisoBilin L A (Wc - uc) (Wc - uc) + h1AnisoBilin L A (Ws - us) (Ws - us)) := by
    linarith [hgap_c, hgap_s, hWc_eq, hWs_eq]
  rw [hrearr]
  have hC_nn : 0 ≤ C_max := by
    have h1 := ((hA_ell p₀).2 ![0, 0, 1]).1; have h2 := ((hA_ell p₀).2 ![0, 0, 1]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  have hs2_le : s ^ 2 ≤ s ^ α + s := by
    have : s ^ 2 ≤ s := by nlinarith only [hs, hs1]
    linarith [Real.rpow_nonneg hs.le α]
  have hsa_le : s ^ α ≤ s ^ α + s := by linarith
  have hgap_sq : (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α +
      roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s) ^ 2 ≤
      (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A + roughPdeHinvC L r₀ C_max ρ ‖ξ‖) ^ 2 * (s ^ α + s) := by
    set X := roughHolderBilinC r₀ ρ ‖ξ‖ * L_A
    set Y := roughPdeHinvC L r₀ C_max ρ ‖ξ‖
    have hX : 0 ≤ X := by dsimp only [X]; unfold roughHolderBilinC; positivity
    have hY : 0 ≤ Y := roughPdeHinvC_nonneg hL hr₀ hC_nn hρ (norm_nonneg ξ)
    have hmax : s ^ α ≤ 1 := Real.rpow_le_one hs.le hs1 hα0.le
    have h1 : X * s ^ α + Y * s ≤ (X + Y) * max (s ^ α) s := by
      have ha : s ^ α ≤ max (s ^ α) s := le_max_left _ _
      have hb : s ≤ max (s ^ α) s := le_max_right _ _
      nlinarith only [hX, hY, ha, hb]
    have hm1 : max (s ^ α) s ≤ 1 := max_le hmax hs1
    have hmnn : 0 ≤ max (s ^ α) s := le_max_of_le_right hs.le
    have hm_sq : (max (s ^ α) s) ^ 2 ≤ s ^ α + s := by
      have hsq : (max (s ^ α) s) ^ 2 ≤ max (s ^ α) s := by nlinarith only [hm1, hmnn]
      have hle : max (s ^ α) s ≤ s ^ α + s :=
        max_le (by linarith) (by linarith [Real.rpow_nonneg hs.le α])
      exact hsq.trans hle
    calc (X * s ^ α + Y * s) ^ 2 ≤ ((X + Y) * max (s ^ α) s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (X + Y) ^ 2 * (max (s ^ α) s) ^ 2 := mul_pow _ _ 2
      _ ≤ (X + Y) ^ 2 * (s ^ α + s) := mul_le_mul_of_nonneg_left hm_sq (sq_nonneg _)
  have h1 : roughConstErrC r₀ C_max ρ * s ^ 2 ≤ roughConstErrC r₀ C_max ρ * (s ^ α + s) :=
    mul_le_mul_of_nonneg_left hs2_le (roughConstErrC_nonneg hr₀ hC_nn hρ)
  have h2 : roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * s ^ α ≤
      roughHolderEnergyC r₀ ρ ‖ξ‖ * L_A * (s ^ α + s) :=
    mul_le_mul_of_nonneg_left hsa_le (by
      unfold roughHolderEnergyC; have := roughGradSupC_nonneg r₀ ρ ‖ξ‖; positivity)
  have h3 : |h1AnisoBilin L A (Wc - uc) (Wc - uc) + h1AnisoBilin L A (Ws - us) (Ws - us)| ≤
      (2 / c_min) * (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A + roughPdeHinvC L r₀ C_max ρ ‖ξ‖) ^ 2 *
        (s ^ α + s) := by
    rw [abs_of_nonneg (add_nonneg hgc_nn hgs_nn)]
    have hsum : h1AnisoBilin L A (Wc - uc) (Wc - uc) + h1AnisoBilin L A (Ws - us) (Ws - us) ≤
        (2 / c_min) * (roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α +
          roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s) ^ 2 :=
      (add_le_add hgc_le hgs_le).trans_eq (by ring)
    exact hsum.trans (by
      have := mul_le_mul_of_nonneg_left hgap_sq (by positivity : (0 : ℝ) ≤ 2 / c_min)
      linarith)
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  unfold roughBdryAsympC
  linarith [hconst, hhol, h1, h2, h3]

/-- **Non-Vacuous `H¹(Q_L)` Rough `C^{0,α}` 3D Anisotropic Boundary Determination:**
Directly upgrades `rough_holder_aniso_bdry_determination_3D` (PR #940) to the non-vacuous Sobolev
space `H¹(Q_L)` with weak conormal DtN pairing `HasEqualWeakH1AnisoDtN`. -/
theorem rough_holder_aniso_bdry_determination_3D_H1 {L α c_min C_max L_A : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have h22_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A → 0 < A p₀ 2 2 := fun hE => by
    have h := ((hE p₀).2 ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hA1_22 : 0 < A₁ p₀ 2 2 := h22_pos hE₁
  have hA2_22 : 0 < A₂ p₀ 2 2 := h22_pos hE₂
  have hQ_eq : ∀ ξ : R2, ξ ≠ 0 →
      A₁ p₀ 2 2 * (A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2) =
      A₂ p₀ 2 2 * (A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2) := by
    intro ξ hξ
    have hQ_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        0 < A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := fun {A} hE => by
      have hsym10 : A p₀ 1 0 = A p₀ 0 1 := by
        have := congrFun (congrFun (hE p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
      have h := ((hE p₀).2 ![ξ 0, ξ 1, 0]).1
      have hdot : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) =
          A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym10]; ring
      have hsum : 0 < ∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_pow two_ne_zero, add_zero]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        exact hξ (by ext j; match j with | 0 => exact h0 | 1 => exact h1)
      rw [hdot] at h; nlinarith
    set Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
    set Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
    have hQ₁ : 0 < Q₁ := hQ_pos hE₁
    have hQ₂ : 0 < Q₂ := hQ_pos hE₂
    set ρ₁ := Real.sqrt (Q₁ / A₁ p₀ 2 2)
    set ρ₂ := Real.sqrt (Q₂ / A₂ p₀ 2 2)
    have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ₁ hA1_22)
    have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ₂ hA2_22)
    have heik₁ : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q₁ := by
      dsimp only [ρ₁]; rw [Real.sq_sqrt (div_nonneg hQ₁.le hA1_22.le)]; field_simp [hA1_22.ne']
    have heik₂ : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q₂ := by
      dsimp only [ρ₂]; rw [Real.sq_sqrt (div_nonneg hQ₂.le hA2_22.le)]; field_simp [hA2_22.ne']
    set r₀ : ℝ := L / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
    have hr₀L : r₀ < L := by dsimp only [r₀]; linarith
    set s_max : ℝ := min 1 (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) / 2)
    have hs_max : 0 < s_max := lt_min zero_lt_one (by
      have := lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1); positivity)
    set C_tot : ℝ := roughBdryAsympC L r₀ c_min C_max L_A ρ₁ ‖ξ‖ +
      roughBdryAsympC L r₀ c_min C_max L_A ρ₂ ‖ξ‖
    have hdiff_le : ∀ s : ℝ, 0 < s → s ≤ s_max →
        roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤
          C_tot * (s ^ α + s) := fun s hs hsm => by
      have hs1 : s ≤ 1 := hsm.trans (min_le_left _ _)
      have hx0s : |x₀ 0| + s < L / 2 := by
        have h := hsm.trans (min_le_right _ _)
        have h' : min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) ≤ L / 2 - |x₀ 0| := min_le_left _ _
        linarith [sub_pos.mpr hx0]
      have hx1s : |x₀ 1| + s < L / 2 := by
        have h := hsm.trans (min_le_right _ _)
        have h' : min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) ≤ L / 2 - |x₀ 1| := min_le_right _ _
        linarith [sub_pos.mpr hx1]
      have heq_c := hdtn (roughWkbCosBdry L r₀ x₀ ξ s) (roughWkbCosBdry L r₀ x₀ ξ s)
        (contDiff_roughWkbCosBdry L r₀ x₀ ξ s) (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
      have heq_s := hdtn (roughWkbSinBdry L r₀ x₀ ξ s) (roughWkbSinBdry L r₀ x₀ ξ s)
        (contDiff_roughWkbSinBdry L r₀ x₀ ξ s) (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
      have h1 := rough_holder_aniso_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₁_cont hE₁ hx0s hx1s ⟨hBNG₁.1, hBNG₁.2.1⟩ hA₁_hol hρ₁ heik₁
      have h2 := rough_holder_aniso_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₂_cont hE₂ hx0s hx1s ⟨hBNG₂.1, hBNG₂.2.1⟩ hA₂_hol hρ₂ heik₂
      set gc := embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
        ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))
      set gs := embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
        ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num))
      have hsub : roughTanMass * (Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)) =
          (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
            weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs -
            roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)) -
          (weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
            weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs -
            roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)) := by linarith [heq_c, heq_s]
      rw [← abs_of_pos roughTanMass_pos, ← abs_mul, hsub]
      refine (abs_sub _ _).trans ?_
      dsimp only [C_tot]; linarith
    have hsqrt_eq : Real.sqrt (A₁ p₀ 2 2 * Q₁) = Real.sqrt (A₂ p₀ 2 2 * Q₂) := by
      by_contra hne
      have hpos : 0 < roughTanMass *
          |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| :=
        mul_pos roughTanMass_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      set M_pos : ℝ := max C_tot 1
      have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      set ε : ℝ := roughTanMass *
        |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| / (4 * M_pos)
      have hε : 0 < ε := by positivity
      set s : ℝ := min s_max (min ε (ε ^ (1 / α)))
      have hs : 0 < s := lt_min hs_max (lt_min hε (Real.rpow_pos_of_pos hε _))
      have hsm : s ≤ s_max := min_le_left _ _
      have hs_ε : s ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
      have hs_α : s ^ α ≤ ε := by
        have h1 : s ≤ ε ^ (1 / α) := (min_le_right _ _).trans (min_le_right _ _)
        calc s ^ α ≤ (ε ^ (1 / α)) ^ α := Real.rpow_le_rpow hs.le h1 hα0.le
          _ = ε ^ ((1 / α) * α) := (Real.rpow_mul hε.le _ _).symm
          _ = ε ^ (1 : ℝ) := by rw [one_div_mul_cancel hα0.ne']
          _ = ε := Real.rpow_one ε
      have hbd := hdiff_le s hs hsm
      have hbad : C_tot * (s ^ α + s) ≤ M_pos * (2 * ε) :=
        mul_le_mul (le_max_left _ _) (by linarith) (by positivity) hM_pos.le
      have h2ε : M_pos * (2 * ε) =
          roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| / 2 := by
        dsimp only [ε]; field_simp [hM_pos.ne']; ring
      linarith
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have h00_eq : A₁ p₀ 2 2 * A₁ p₀ 0 0 = A₂ p₀ 2 2 * A₂ p₀ 0 0 := by
    have h := hQ_eq (WithLp.toLp 2 ![1, 0]) (fun h => by
      have := congrArg (fun v : R2 => v 0) h; norm_num at this)
    simpa using h
  have h11_eq : A₁ p₀ 2 2 * A₁ p₀ 1 1 = A₂ p₀ 2 2 * A₂ p₀ 1 1 := by
    have h := hQ_eq (WithLp.toLp 2 ![0, 1]) (fun h => by
      have := congrArg (fun v : R2 => v 1) h; norm_num at this)
    simpa using h
  have h01_eq : A₁ p₀ 2 2 * A₁ p₀ 0 1 = A₂ p₀ 2 2 * A₂ p₀ 0 1 := by
    have h := hQ_eq (WithLp.toLp 2 ![1, 1]) (fun h => by
      have := congrArg (fun v : R2 => v 0) h; norm_num at this)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at h
    linarith
  have h22_sq : A₁ p₀ 2 2 ^ 2 = A₂ p₀ 2 2 ^ 2 := by
    calc A₁ p₀ 2 2 ^ 2 = A₁ p₀ 2 2 ^ 2 * (A₁ p₀ 0 0 * A₁ p₀ 1 1 - A₁ p₀ 0 1 ^ 2) := by
          rw [hBNG₁.2.2, mul_one]
      _ = (A₁ p₀ 2 2 * A₁ p₀ 0 0) * (A₁ p₀ 2 2 * A₁ p₀ 1 1) - (A₁ p₀ 2 2 * A₁ p₀ 0 1) ^ 2 := by
          ring
      _ = (A₂ p₀ 2 2 * A₂ p₀ 0 0) * (A₂ p₀ 2 2 * A₂ p₀ 1 1) - (A₂ p₀ 2 2 * A₂ p₀ 0 1) ^ 2 := by
          rw [h00_eq, h11_eq, h01_eq]
      _ = A₂ p₀ 2 2 ^ 2 * (A₂ p₀ 0 0 * A₂ p₀ 1 1 - A₂ p₀ 0 1 ^ 2) := by ring
      _ = A₂ p₀ 2 2 ^ 2 := by rw [hBNG₂.2.2, mul_one]
  have h22_eq : A₁ p₀ 2 2 = A₂ p₀ 2 2 := by nlinarith
  have he00 : A₁ p₀ 0 0 = A₂ p₀ 0 0 := mul_left_cancel₀ hA1_22.ne' (h22_eq ▸ h00_eq)
  have he11 : A₁ p₀ 1 1 = A₂ p₀ 1 1 := mul_left_cancel₀ hA1_22.ne' (h22_eq ▸ h11_eq)
  have he01 : A₁ p₀ 0 1 = A₂ p₀ 0 1 := mul_left_cancel₀ hA1_22.ne' (h22_eq ▸ h01_eq)
  have hsym₁ : ∀ i j, A₁ p₀ j i = A₁ p₀ i j := fun i j => by
    have := congrFun (congrFun (hE₁ p₀).1 i) j; simpa [Matrix.transpose_apply] using this
  have hsym₂ : ∀ i j, A₂ p₀ j i = A₂ p₀ i j := fun i j => by
    have := congrFun (congrFun (hE₂ p₀).1 i) j; simpa [Matrix.transpose_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact he00
  · exact he01
  · rw [hBNG₁.1, hBNG₂.1]
  · rw [hsym₁ 0 1, hsym₂ 0 1]; exact he01
  · exact he11
  · rw [hBNG₁.2.1, hBNG₂.2.1]
  · rw [hsym₁ 0 2, hsym₂ 0 2, hBNG₁.1, hBNG₂.1]
  · rw [hsym₁ 1 2, hsym₂ 1 2, hBNG₁.2.1, hBNG₂.2.1]
  · exact h22_eq

/-- **Non-Vacuous `H¹(Q_L)` Rough `C^{0,α}` Lipschitz Boundary Stability (`H^{1/2} → H^{-1/2}`):**
Directly upgrades `rough_holder_aniso_bdry_lipschitz_stability_3D` (PR #941) using the proved
weak `H¹(Q_L)` conormal DtN pairing with ZERO `ContDiff ℝ 2 u` hypothesis. -/
theorem rough_holder_aniso_bdry_lipschitz_stability_3D_H1 {L α c_min C_max L_A ε : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A) (hε : 0 ≤ ε)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hDtN_eps : ∀ (ξ : R2) (s : ℝ), ξ ≠ 0 → 0 < s → s ≤ 1 →
      |x₀ 0| + s < L / 2 → |x₀ 1| + s < L / 2 →
      let gc := embH1 L hL (roughWkbCosBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num))
      let gs := embH1 L hL (roughWkbSinBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num))
      |(weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs) -
        (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs)| ≤ ε) :
    ∀ i j : Fin 3,
      |A₁ (pt3 x₀ (-L / 2)) i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤
        (anisoBdryInvConst c_min C_max / roughTanMass) * ε := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have h22_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A → 0 < A p₀ 2 2 := fun hE => by
    have h := ((hE p₀).2 ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hA1_22 : 0 < A₁ p₀ 2 2 := h22_pos hE₁
  have hA2_22 : 0 < A₂ p₀ 2 2 := h22_pos hE₂
  have hdir : ∀ ξ : R2, ξ ≠ 0 →
      let Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
      let Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
      |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ ε / roughTanMass := by
    intro ξ hξ Q₁ Q₂
    have hξ2_pos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ξ 0 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : ξ 1 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact hξ (by ext k; match k with | 0 => exact h0 | 1 => exact h1)
    have hQ_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        0 < A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := fun {A} hE => by
      have hsym : A p₀ 1 0 = A p₀ 0 1 := by
        have := congrFun (congrFun (hE p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
      have h := ((hE p₀).2 ![ξ 0, ξ 1, 0]).1
      have h1 : (∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2) = ξ 0 ^ 2 + ξ 1 ^ 2 := by
        simp [Fin.sum_univ_three]
      have h2 : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) =
          A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym]; ring
      rw [h1, h2] at h; nlinarith [mul_pos hc_min hξ2_pos]
    have hQ1 : 0 < Q₁ := hQ_pos hE₁
    have hQ2 : 0 < Q₂ := hQ_pos hE₂
    set r₀ : ℝ := L / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
    have hr₀L : r₀ < L := by dsimp only [r₀]; linarith
    set ρ₁ : ℝ := Real.sqrt (Q₁ / A₁ p₀ 2 2)
    set ρ₂ : ℝ := Real.sqrt (Q₂ / A₂ p₀ 2 2)
    have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ1 hA1_22)
    have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ2 hA2_22)
    have heik₁ : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q₁ := by
      dsimp only [ρ₁]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA1_22.le)]; field_simp [hA1_22.ne']
    have heik₂ : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q₂ := by
      dsimp only [ρ₂]; rw [Real.sq_sqrt (div_nonneg hQ2.le hA2_22.le)]; field_simp [hA2_22.ne']
    set s_max : ℝ := min 1 (min ((r₀ - |x₀ 0|) / 2) ((r₀ - |x₀ 1|) / 2))
    have hs_max : 0 < s_max := lt_min zero_lt_one (lt_min (by linarith) (by linarith))
    set C_tot : ℝ := roughBdryAsympC L r₀ c_min C_max L_A ρ₁ ‖ξ‖ +
      roughBdryAsympC L r₀ c_min C_max L_A ρ₂ ‖ξ‖
    have hbound : ∀ s : ℝ, 0 < s → s ≤ s_max →
        roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤
          ε + C_tot * (s ^ α + s) := fun s hs hsm => by
      have hs1 : s ≤ 1 := hsm.trans (min_le_left _ _)
      have hx0s : |x₀ 0| + s < L / 2 := by
        have := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
        dsimp only [r₀] at this hx0; linarith
      have hx1s : |x₀ 1| + s < L / 2 := by
        have := hsm.trans ((min_le_right _ _).trans (min_le_right _ _))
        dsimp only [r₀] at this hx1; linarith
      have h1 := rough_holder_aniso_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₁_cont hE₁ hx0s hx1s ⟨hBNG₁.1, hBNG₁.2.1⟩ hA₁_hol hρ₁ heik₁
      have h2 := rough_holder_aniso_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₂_cont hE₂ hx0s hx1s ⟨hBNG₂.1, hBNG₂.2.1⟩ hA₂_hol hρ₂ heik₂
      have heps := hDtN_eps ξ s hξ hs hs1 hx0s hx1s
      set gc := embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
        ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))
      set gs := embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
        ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num))
      have hsub : roughTanMass * (Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)) =
          ((weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
            weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs) -
           (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
            weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs)) +
          (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
            weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs -
            roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)) -
          (weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
            weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs -
            roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)) := by ring
      rw [← abs_of_pos roughTanMass_pos, ← abs_mul, hsub]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      change |(weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs) -
        (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs)| ≤ ε at heps
      change |weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs -
          roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)| ≤ _ at h1
      change |weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs -
          roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ _ at h2
      dsimp only [C_tot]; linarith [h1, h2, heps]
    have hmul_le :
        roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ ε := by
      by_contra hgt; push Not at hgt
      set gap : ℝ := roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| - ε
      have hgap : 0 < gap := sub_pos.mpr hgt
      set M_pos : ℝ := max C_tot 1
      have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      set δ : ℝ := gap / (4 * M_pos)
      have hδ : 0 < δ := by positivity
      set s : ℝ := min s_max (min δ (δ ^ (1 / α)))
      have hs : 0 < s := lt_min hs_max (lt_min hδ (Real.rpow_pos_of_pos hδ _))
      have hs_δ : s ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
      have hs_α : s ^ α ≤ δ := by
        have h1 : s ≤ δ ^ (1 / α) := (min_le_right _ _).trans (min_le_right _ _)
        calc s ^ α ≤ (δ ^ (1 / α)) ^ α := Real.rpow_le_rpow hs.le h1 hα0.le
          _ = δ ^ ((1 / α) * α) := (Real.rpow_mul hδ.le _ _).symm
          _ = δ := by rw [one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hb := hbound s hs (min_le_left _ _)
      have hbad : C_tot * (s ^ α + s) ≤ M_pos * (2 * δ) :=
        mul_le_mul (le_max_left _ _) (by linarith) (by positivity) hM_pos.le
      have h2δ : M_pos * (2 * δ) = gap / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']; ring
      linarith
    exact (le_div_iff₀ roughTanMass_pos).mpr (by linarith)
  have hQ_eq_dir : ∀ (ξ : R2) (hξ : ξ ≠ 0),
      let Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
      let Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
      |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ ε / roughTanMass := hdir
  have h00 := hQ_eq_dir (e2 0) (fun h => by have := congrArg (fun v : R2 => v 0) h; simp at this)
  have h11 := hQ_eq_dir (e2 1) (fun h => by have := congrArg (fun v : R2 => v 1) h; simp at this)
  have h01 := hQ_eq_dir (e2 0 + e2 1)
    (fun h => by have := congrArg (fun v : R2 => v 0) h; simp at this)
  simp only [e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11, PiLp.add_apply,
    zero_pow two_ne_zero, one_pow, mul_zero, mul_one, add_zero, zero_add] at h00 h11 h01
  have hst := aniso_bdry_normal_gauge_inversion_stability_3D hc_min
    (div_nonneg hε roughTanMass_pos.le)
    (hE₁ p₀).1 (hE₂ p₀).1 (hE₁ p₀).2 (hE₂ p₀).2 hBNG₁ hBNG₂ h00 h11
    (by simpa [mul_add, add_mul] using h01)
  intro i j
  have h := hst i j
  simpa [div_mul_eq_mul_div, mul_div_assoc] using h

/-- **Non-Vacuous `H¹(Q_L)` Zero-Smoothness `C^{0,α}` Explicit Hölder Boundary Stability
(`H¹(∂Q_L)` DtN norm, `O(ε^{α / (α + 2)})`):** directly upgrades
`rough_holder_aniso_bdry_holder_stability_3D` (PR #941) from the vacuous `C²` solver hypothesis
to the genuine Hilbert-space weak conormal DtN pairing `weakAnisoDtNPairing` in `H¹(Q_L)`. -/
theorem rough_holder_aniso_bdry_holder_stability_3D_H1 {L α c_min C_max L_A ε : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hε0 : 0 < ε)
    (hε_small : ε ≤ (min 1 (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))) ^ (α + 2))
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hDtN_H1 : ∀ (ξ : R2) (s : ℝ), ξ ≠ 0 → 0 < s → s ≤ 1 →
      |x₀ 0| + s < L / 2 → |x₀ 1| + s < L / 2 →
      let gc := embH1 L hL (roughWkbCosBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num))
      let gs := embH1 L hL (roughWkbSinBdry L (L / 2) x₀ ξ s)
        ((contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num))
      |(weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
        weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs) -
       (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
        weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs)| ≤ ε / s ^ 2) :
    ∀ i j : Fin 3,
      |A₁ (pt3 x₀ (-L / 2)) i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤
        (anisoBdryInvConst c_min C_max / roughTanMass) *
          (1 + 4 * roughBdryUniformC L (L / 2) c_min C_max L_A) * ε ^ (α / (α + 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hcC : c_min ≤ C_max := (abs_entry_le_of_isAnisoElliptic hc_min hE₁).1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hcC
  set s_max : ℝ := min 1 (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))
  have hs_max : 0 < s_max := lt_min zero_lt_one (lt_min (by linarith) (by linarith))
  set s : ℝ := ε ^ (1 / (α + 2))
  have ha2 : 0 < α + 2 := by linarith
  have hs : 0 < s := Real.rpow_pos_of_pos hε0 _
  have hsm : s ≤ s_max := by
    calc s = ε ^ (1 / (α + 2)) := rfl
      _ ≤ (s_max ^ (α + 2)) ^ (1 / (α + 2)) :=
          Real.rpow_le_rpow hε0.le hε_small (by positivity)
      _ = s_max ^ ((α + 2) * (1 / (α + 2))) := (Real.rpow_mul hs_max.le _ _).symm
      _ = s_max ^ (1 : ℝ) := by rw [mul_one_div_cancel ha2.ne']
      _ = s_max := Real.rpow_one _
  have hs1 : s ≤ 1 := hsm.trans (min_le_left _ _)
  have hsx0 : |x₀ 0| + s < L / 2 := by
    have := hsm.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hsx1 : |x₀ 1| + s < L / 2 := by
    have := hsm.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hs_α : s ^ α = ε ^ (α / (α + 2)) := by
    dsimp only [s]; rw [← Real.rpow_mul hε0.le]; congr 1; ring
  have hs_le_α : s ≤ s ^ α := by
    conv_lhs => rw [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 hα1
  have hε_s2 : ε / s ^ 2 = ε ^ (α / (α + 2)) := by
    dsimp only [s]
    rw [← Real.rpow_natCast (ε ^ (1 / (α + 2))) 2, ← Real.rpow_mul hε0.le]
    conv_lhs => arg 1; rw [show (ε : ℝ) = ε ^ (1 : ℝ) from (Real.rpow_one ε).symm]
    rw [← Real.rpow_sub hε0]
    congr 1; push_cast; field_simp [ha2.ne']; ring
  set C_U : ℝ := roughBdryUniformC L (L / 2) c_min C_max L_A
  set δ_Q : ℝ := ((1 + 4 * C_U) * ε ^ (α / (α + 2))) / roughTanMass
  have h22_bd : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
      c_min ≤ A p₀ 2 2 ∧ A p₀ 2 2 ≤ C_max := fun hE => by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using (hE p₀).2 ![0, 0, 1]
  have hdir : ∀ ξ : R2, 1 ≤ ‖ξ‖ → ‖ξ‖ ≤ Real.sqrt 2 →
      let Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
      let Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
      |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ δ_Q := by
    intro ξ hξ1 hξ2 Q₁ Q₂
    have hξ : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ1; linarith
    have hξsq : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hQ_bd : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        c_min ≤ A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ∧
        A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ≤ 2 * C_max :=
      fun {A} hE => by
        have hsym : A p₀ 1 0 = A p₀ 0 1 := by
          have := congrFun (congrFun (hE p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
        have h : c_min * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
            A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ∧
            A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ≤
              C_max * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
          have h0 := (hE p₀).2 ![ξ 0, ξ 1, 0]
          have h1 : (∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2) = ξ 0 ^ 2 + ξ 1 ^ 2 := by
            simp [Fin.sum_univ_three]
          have h2 : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) =
              A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
            simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym]; ring
          rwa [h1, h2] at h0
        have h1 : 1 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
          rw [hξsq]; exact (one_pow 2).symm.le.trans (pow_le_pow_left₀ zero_le_one hξ1 2)
        have h2 : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ 2 := by
          rw [hξsq]
          exact (pow_le_pow_left₀ (norm_nonneg _) hξ2 2).trans_eq (Real.sq_sqrt (by norm_num))
        exact ⟨by nlinarith only [h.1, h1, hc_min], by nlinarith only [h.2, h2, hC_pos]⟩
    have hQ1 := hQ_bd hE₁; have hQ2 := hQ_bd hE₂
    have hA1_22 := h22_bd hE₁; have hA2_22 := h22_bd hE₂
    set ρ₁ := Real.sqrt (Q₁ / A₁ p₀ 2 2); set ρ₂ := Real.sqrt (Q₂ / A₂ p₀ 2 2)
    have hρ₁_lo : Real.sqrt (c_min / C_max) ≤ ρ₁ := Real.sqrt_le_sqrt
      (div_le_div₀ (hc_min.le.trans hQ1.1) hQ1.1 (lt_of_lt_of_le hc_min hA1_22.1) hA1_22.2)
    have hρ₁_hi : ρ₁ ≤ Real.sqrt (2 * C_max / c_min) := Real.sqrt_le_sqrt
      (div_le_div₀ (by positivity) hQ1.2 hc_min hA1_22.1)
    have hρ₂_lo : Real.sqrt (c_min / C_max) ≤ ρ₂ := Real.sqrt_le_sqrt
      (div_le_div₀ (hc_min.le.trans hQ2.1) hQ2.1 (lt_of_lt_of_le hc_min hA2_22.1) hA2_22.2)
    have hρ₂_hi : ρ₂ ≤ Real.sqrt (2 * C_max / c_min) := Real.sqrt_le_sqrt
      (div_le_div₀ (by positivity) hQ2.2 hc_min hA2_22.1)
    have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hc_min hC_pos)) hρ₁_lo
    have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hc_min hC_pos)) hρ₂_lo
    have heik₁ : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q₁ := by
      dsimp only [ρ₁]
      rw [Real.sq_sqrt (div_nonneg (by linarith [hQ1.1]) (by linarith [hA1_22.1])),
        mul_div_cancel₀ _ (by linarith [hA1_22.1] : A₁ p₀ 2 2 ≠ 0)]
    have heik₂ : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q₂ := by
      dsimp only [ρ₂]
      rw [Real.sq_sqrt (div_nonneg (by linarith [hQ2.1]) (by linarith [hA2_22.1])),
        mul_div_cancel₀ _ (by linarith [hA2_22.1] : A₂ p₀ 2 2 ≠ 0)]
    have hdtn := hDtN_H1 ξ s hξ hs hs1 hsx0 hsx1
    have ha1 := rough_holder_aniso_bdry_energy_asymp_3D_H1 (r₀ := L / 2) hL (by positivity)
      (by linarith) hs hs1 hα0 hα1 hc_min hLA hA₁_cont hE₁ hsx0 hsx1 ⟨hBNG₁.1, hBNG₁.2.1⟩ hA₁_hol
      hρ₁ heik₁
    have ha2 := rough_holder_aniso_bdry_energy_asymp_3D_H1 (r₀ := L / 2) hL (by positivity)
      (by linarith) hs hs1 hα0 hα1 hc_min hLA hA₂_cont hE₂ hsx0 hsx1 ⟨hBNG₂.1, hBNG₂.2.1⟩ hA₂_hol
      hρ₂ heik₂
    have hC1 : roughBdryAsympC L (L / 2) c_min C_max L_A ρ₁ ‖ξ‖ ≤ C_U :=
      roughBdryAsympC_le_uniform hL (by positivity) hc_min hcC hLA (norm_nonneg _) hξ2 hρ₁_lo hρ₁_hi
    have hC2 : roughBdryAsympC L (L / 2) c_min C_max L_A ρ₂ ‖ξ‖ ≤ C_U :=
      roughBdryAsympC_le_uniform hL (by positivity) hc_min hcC hLA (norm_nonneg _) hξ2 hρ₂_lo hρ₂_hi
    set gc := embH1 L hL (roughWkbCosBdry L (L / 2) x₀ ξ s)
      ((contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num))
    set gs := embH1 L hL (roughWkbSinBdry L (L / 2) x₀ ξ s)
      ((contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num))
    have hrew : roughTanMass * (Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)) =
        ((weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs) -
         (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs)) -
        (weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs -
          roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)) +
        (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs -
          roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)) := by ring
    have hmain : roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤
        (1 + 4 * C_U) * ε ^ (α / (α + 2)) := by
      rw [← abs_of_pos roughTanMass_pos, ← abs_mul, hrew]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      have hss : s ^ α + s ≤ 2 * ε ^ (α / (α + 2)) := by linarith [hs_α, hs_le_α]
      have hCU_nn : 0 ≤ C_U :=
        (add_nonneg (add_nonneg (roughConstErrC_nonneg (by positivity) hC_pos.le hρ₁)
          (mul_nonneg (by
            unfold roughHolderEnergyC
            have := roughGradSupC_nonneg (L / 2) ρ₁ ‖ξ‖; positivity) hLA))
          (by positivity)).trans hC1
      have hsumC : (roughBdryAsympC L (L / 2) c_min C_max L_A ρ₁ ‖ξ‖ +
            roughBdryAsympC L (L / 2) c_min C_max L_A ρ₂ ‖ξ‖) * (s ^ α + s) ≤
          (2 * C_U) * (2 * ε ^ (α / (α + 2))) :=
        mul_le_mul (by linarith) hss (by positivity) (by positivity)
      change |(weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs) -
        (weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs)| ≤ ε / s ^ 2 at hdtn
      rw [hε_s2] at hdtn
      change |weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gc gc +
          weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ gs gs -
          roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)| ≤ _ at ha1
      change |weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gc gc +
          weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ gs gs -
          roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ _ at ha2
      linarith [ha1, ha2, hdtn, hsumC]
    dsimp only [δ_Q]
    rw [le_div_iff₀ roughTanMass_pos, mul_comm]; exact hmain
  have hne0 : ‖e2 0‖ = 1 := by simp [e2]
  have hne1 : ‖e2 1‖ = 1 := by simp [e2]
  have hne01 : ‖e2 0 + e2 1‖ = Real.sqrt 2 := by
    have hsq : ‖e2 0 + e2 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]; norm_num
    calc ‖e2 0 + e2 1‖ = Real.sqrt (‖e2 0 + e2 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 2 := by rw [hsq]
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have h00 := hdir (e2 0) (by rw [hne0]) (by rw [hne0]; exact hsqrt2_ge1)
  have h11 := hdir (e2 1) (by rw [hne1]) (by rw [hne1]; exact hsqrt2_ge1)
  have h01 := hdir (e2 0 + e2 1) (by rw [hne01]; exact hsqrt2_ge1) (by rw [hne01])
  simp only [e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11, PiLp.add_apply,
    zero_pow two_ne_zero, one_pow, mul_zero, mul_one, add_zero, zero_add] at h00 h11 h01
  have hCU_nn : 0 ≤ C_U := by
    have h1 := roughBdryAsympC_le_uniform (r₀ := L / 2) hL (by positivity) hc_min hcC hLA
      (le_refl 0) (by positivity : (0 : ℝ) ≤ Real.sqrt 2) (le_refl (Real.sqrt (c_min / C_max)))
      (Real.sqrt_le_sqrt (div_le_div₀ (by positivity) (by linarith) hc_min hcC))
    have h2 : 0 ≤ roughBdryAsympC L (L / 2) c_min C_max L_A (Real.sqrt (c_min / C_max)) 0 := by
      unfold roughBdryAsympC roughHolderEnergyC
      have hρ : 0 < Real.sqrt (c_min / C_max) := Real.sqrt_pos.mpr (div_pos hc_min hC_pos)
      have := roughGradSupC_nonneg (L / 2) (Real.sqrt (c_min / C_max)) 0
      have := roughConstErrC_nonneg (by positivity : 0 < L / 2) hC_pos.le hρ
      positivity
    exact h2.trans h1
  have hδ_nn : 0 ≤ δ_Q := div_nonneg (mul_nonneg (by linarith) (by positivity)) roughTanMass_pos.le
  have hst := aniso_bdry_normal_gauge_inversion_stability_3D hc_min hδ_nn
    (hE₁ p₀).1 (hE₂ p₀).1 (hE₁ p₀).2 (hE₂ p₀).2 hBNG₁ hBNG₂ h00 h11
    (by simpa [mul_add, add_mul] using h01)
  intro i j
  have h := hst i j
  dsimp only [δ_Q, C_U] at h
  calc |A₁ p₀ i j - A₂ p₀ i j|
      ≤ anisoBdryInvConst c_min C_max *
          (((1 + 4 * roughBdryUniformC L (L / 2) c_min C_max L_A) * ε ^ (α / (α + 2))) /
            roughTanMass) := h
    _ = (anisoBdryInvConst c_min C_max / roughTanMass) *
          (1 + 4 * roughBdryUniformC L (L / 2) c_min C_max L_A) * ε ^ (α / (α + 2)) := by ring

/-! ## Section 2: Non-Vacuous Real-Analytic 3D Anisotropic Calderón Recovery (`H¹(Q_L)`) -/

/-- Leibniz rule difference when all lower derivatives `k < m` (`1 ≤ m`) match. -/
private lemma iteratedDeriv_mul_sub_of_lt_eq_h1 {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    {m : ℕ} (hm : 1 ≤ m)
    (hflt : ∀ k < m, iteratedDeriv k f₁ 0 = iteratedDeriv k f₂ 0)
    (hglt : ∀ k < m, iteratedDeriv k g₁ 0 = iteratedDeriv k g₂ 0) :
    iteratedDeriv m (fun τ => f₁ τ * g₁ τ) 0 - iteratedDeriv m (fun τ => f₂ τ * g₂ τ) 0 =
      f₁ 0 * (iteratedDeriv m g₁ 0 - iteratedDeriv m g₂ 0) +
      (iteratedDeriv m f₁ 0 - iteratedDeriv m f₂ 0) * g₁ 0 := by
  rw [iteratedDeriv_fun_mul (hf₁.contDiffAt.of_le (by simp)) (hg₁.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_mul (hf₂.contDiffAt.of_le (by simp)) (hg₂.contDiffAt.of_le (by simp)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  have hmid : ∑ k ∈ Finset.range (m - 1),
      ((m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f₁ 0 * iteratedDeriv (m - (k + 1)) g₁ 0 -
       (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f₂ 0 *
         iteratedDeriv (m - (k + 1)) g₂ 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hkm : k + 1 < m := by have := Finset.mem_range.mp hk; omega
      have hmk : m - (k + 1) < m := by omega
      rw [hflt (k + 1) hkm, hglt (m - (k + 1)) hmk, sub_self]
  have hm_eq : m - 1 + 1 = m := by omega
  have hsum_split : ∑ i ∈ Finset.range m,
      ((m.choose i : ℝ) * iteratedDeriv i f₁ 0 * iteratedDeriv (m - i) g₁ 0 -
       (m.choose i : ℝ) * iteratedDeriv i f₂ 0 * iteratedDeriv (m - i) g₂ 0) =
      ((m.choose 0 : ℝ) * iteratedDeriv 0 f₁ 0 * iteratedDeriv m g₁ 0 -
       (m.choose 0 : ℝ) * iteratedDeriv 0 f₂ 0 * iteratedDeriv m g₂ 0) := by
    have hrange : Finset.range m = Finset.range (m - 1 + 1) := by rw [hm_eq]
    rw [hrange, Finset.sum_range_succ', hmid, zero_add, Nat.sub_zero]
  rw [hsum_split]
  have hf0 : f₁ 0 = f₂ 0 := by simpa [iteratedDeriv_zero] using hflt 0 (by omega)
  have hg0 : g₁ 0 = g₂ 0 := by simpa [iteratedDeriv_zero] using hglt 0 (by omega)
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    iteratedDeriv_zero, hf0, hg0]
  ring

/-- **Non-Vacuous `H¹(Q_L)` Base Case (`m = 0`): Boundary Value Determination in Boundary Normal
Gauge:** directly upgrades `aniso_bdry_value_determination_3D` (PR #935) to
`HasEqualWeakH1AnisoDtN`. -/
theorem aniso_bdry_value_determination_3D_H1 {L c_min C_max r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hA₁_c : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j) := fun i j => (hA₁ i j).continuous
  have hA₂_c : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j) := fun i j => (hA₂ i j).continuous
  have hA22_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A → 0 < A p₀ 2 2 := by
    intro A hE
    have h := (hE p₀).2 (fun i : Fin 3 => if i = 2 then 1 else 0)
    have hsum : (∑ i : Fin 3, (if i = (2 : Fin 3) then (1 : ℝ) else 0) ^ 2) = 1 := by simp
    have hdot : dotProduct (fun i : Fin 3 => if i = 2 then 1 else 0)
        ((A p₀).mulVec (fun i : Fin 3 => if i = 2 then 1 else 0)) = A p₀ 2 2 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hsum, hdot] at h; linarith [h.1]
  have hA1_22 : 0 < A₁ p₀ 2 2 := hA22_pos hE₁
  have hA2_22 : 0 < A₂ p₀ 2 2 := hA22_pos hE₂
  have hquad_eq : ∀ ξ : R2, ξ ≠ 0 →
      A₁ p₀ 2 2 * (∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β) =
      A₂ p₀ 2 2 * (∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * ξ α * ξ β) := by
    intro ξ hξ
    have hq_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        0 < ∑ α : Fin 2, ∑ β : Fin 2, A p₀ α.castSucc β.castSucc * ξ α * ξ β := by
      intro A hE
      let v : Fin 3 → ℝ := ![ξ 0, ξ 1, 0]
      have h := (hE p₀).2 v
      have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
        simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, sq]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith only [hle, mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith only [hle, mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1)]
        exact hξ (by ext j; fin_cases j <;> simp [h0, h1])
      have hdot : dotProduct v ((A p₀).mulVec v) =
          ∑ α : Fin 2, ∑ β : Fin 2, A p₀ α.castSucc β.castSucc * ξ α * ξ β := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, v]; ring
      rw [hdot] at h; nlinarith only [h.1, hv_pos, hc_min]
    set Q1 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β
    set Q2 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * ξ α * ξ β
    have hQ1 : 0 < Q1 := hq_pos hE₁
    have hQ2 : 0 < Q2 := hq_pos hE₂
    set ρ₁ : ℝ := Real.sqrt (Q1 / A₁ p₀ 2 2)
    set ρ₂ : ℝ := Real.sqrt (Q2 / A₂ p₀ 2 2)
    have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ1 hA1_22)
    have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ2 hA2_22)
    have heik1 : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q1 := by
      dsimp only [ρ₁]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA1_22.le)]; field_simp [hA1_22.ne']
    have heik2 : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q2 := by
      dsimp only [ρ₂]; rw [Real.sq_sqrt (div_nonneg hQ2.le hA2_22.le)]; field_simp [hA2_22.ne']
    have heik1_neg : A₁ p₀ 2 2 * ρ₁ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [heik1]; dsimp only [Q1]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    have heik2_neg : A₂ p₀ 2 2 * ρ₂ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [heik2]; dsimp only [Q2]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    set r₀ : ℝ := min (r_g / 2) (L / 2)
    have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set s_max : ℝ := min 1 (min (r_g / 2) (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)))
    have hs_max : 0 < s_max :=
      lt_min zero_lt_one (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
    have hs_le1 : s_max ≤ 1 := min_le_left _ _
    have hs_rg : s_max / 2 + r₀ < r_g := by
      have h1 : s_max ≤ r_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : r₀ ≤ r_g / 2 := min_le_left _ _
      linarith
    have hs_box0 : s_max / 2 < L / 2 - |x₀ 0| := by
      have h1 : s_max ≤ L / 2 - |x₀ 0| :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hs_box1 : s_max / 2 < L / 2 - |x₀ 1| := by
      have h1 : s_max ≤ L / 2 - |x₀ 1| :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    obtain ⟨CA1, hCA1_nn, hCA1⟩ := wkb_bilinear_asymptotic_bound (A₁ := A₁) (A₂ := A₁) (B := A₁)
      hA₁ hL hρ₁ hr₀ zero_lt_one hr₀L (fun x hx => by
        obtain ⟨a, b, c, d, _⟩ := hBNG₁ x hx; exact ⟨a, b, c, d⟩)
      0 2 (fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)) hs_le1 (by linarith) hs_rg hs_box0 hs_box1
    obtain ⟨CA2, hCA2_nn, hCA2⟩ := wkb_bilinear_asymptotic_bound (A₁ := A₂) (A₂ := A₂) (B := A₂)
      hA₂ hL hρ₂ hr₀ zero_lt_one hr₀L (fun x hx => by
        obtain ⟨a, b, c, d, _⟩ := hBNG₂ x hx; exact ⟨a, b, c, d⟩)
      0 2 (fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)) hs_le1 (by linarith) hs_rg hs_box0 hs_box1
    obtain ⟨G1p, hG1p_nn, hG1p⟩ :=
      wkbQuasimode_H1_uniform_bound A₁ hL hρ₁ hr₀ 2 hs_le1 hs_box0 hs_box1
    obtain ⟨G1m, hG1m_nn, hG1m⟩ :=
      wkbQuasimode_H1_uniform_bound A₁ hL hρ₁ hr₀ 2 hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨G2p, hG2p_nn, hG2p⟩ :=
      wkbQuasimode_H1_uniform_bound A₂ hL hρ₂ hr₀ 2 hs_le1 hs_box0 hs_box1
    obtain ⟨G2m, hG2m_nn, hG2m⟩ :=
      wkbQuasimode_H1_uniform_bound A₂ hL hρ₂ hr₀ 2 hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨R1p, hR1p_nn, hR1p⟩ := wkbQuasimode_L2_residual hA₁ hL hρ₁ hr₀ hA1_22.ne' hBNG₁ heik1
      (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R1m, hR1m_nn, hR1m⟩ := wkbQuasimode_L2_residual hA₁ hL hρ₁ hr₀ hA1_22.ne' hBNG₁
      heik1_neg (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R2p, hR2p_nn, hR2p⟩ := wkbQuasimode_L2_residual hA₂ hL hρ₂ hr₀ hA2_22.ne' hBNG₂ heik2
      (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R2m, hR2m_nn, hR2m⟩ := wkbQuasimode_L2_residual hA₂ hL hρ₂ hr₀ hA2_22.ne' hBNG₂
      heik2_neg (by norm_num : 1 ≤ 2) hs_le1 hs_rg hs_box0 hs_box1
    have hM_ell : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        ∀ x : R3, ∀ i j : Fin 3, |A x i j| ≤ max C_max 0 := fun hE x i j =>
      ((abs_entry_le_of_isAnisoElliptic hc_min hE).2 x i j).trans (le_max_left _ _)
    set M_A : ℝ := max C_max 0
    set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
    set CP1 : ℝ := 3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt G1p +
      Real.sqrt G1m * Real.sqrt (κ * R1p) + Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p))
    set CP2 : ℝ := 3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt G2p +
      Real.sqrt G2m * Real.sqrt (κ * R2p) + Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p))
    set L1 : ℂ := ((chiIntegral2D / (2 * ρ₁) ^ 1 * (Q1 + A₁ p₀ 2 2 * ρ₁ ^ 2) : ℝ) : ℂ)
    set L2 : ℂ := ((chiIntegral2D / (2 * ρ₂) ^ 1 * (Q2 + A₂ p₀ 2 2 * ρ₂ ^ 2) : ℝ) : ℂ)
    have hL_eq : L1 = L2 := eq_of_norm_sub_le_mul_s hs_max
      (by positivity : 0 ≤ CA1 + CA2 + CP1 + CP2) fun s hs hss => by
        have hs1 : s ≤ 1 := hss.trans hs_le1
        have hgp_sm : ContDiff ℝ 2 (wkbBdryTrace L x₀ ξ r₀ hr₀ s) :=
          (contDiff_wkbBdryTrace L x₀ ξ r₀ hr₀ s).of_le (by simp)
        have hgm_sm : ContDiff ℝ 2 (wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s) :=
          (contDiff_wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s).of_le (by simp)
        have hv1p_sm : ContDiff ℝ 2 (wkbQuasimode A₁ L x₀ ξ ρ₁ r₀ hr₀ 2 s) :=
          (contDiff_wkbQuasimode A₁ L x₀ ξ ρ₁ r₀ hr₀ 2 s).of_le (by simp)
        have hv1m_sm : ContDiff ℝ 2 (wkbQuasimode A₁ L x₀ (-ξ) ρ₁ r₀ hr₀ 2 s) :=
          (contDiff_wkbQuasimode A₁ L x₀ (-ξ) ρ₁ r₀ hr₀ 2 s).of_le (by simp)
        have hv2p_sm : ContDiff ℝ 2 (wkbQuasimode A₂ L x₀ ξ ρ₂ r₀ hr₀ 2 s) :=
          (contDiff_wkbQuasimode A₂ L x₀ ξ ρ₂ r₀ hr₀ 2 s).of_le (by simp)
        have hv2m_sm : ContDiff ℝ 2 (wkbQuasimode A₂ L x₀ (-ξ) ρ₂ r₀ hr₀ 2 s) :=
          (contDiff_wkbQuasimode A₂ L x₀ (-ξ) ρ₂ r₀ hr₀ 2 s).of_le (by simp)
        have hs0' : s / 2 < L / 2 - |x₀ 0| := by linarith
        have hs1' : s / 2 < L / 2 - |x₀ 1| := by linarith
        have hu1p_eq :=
          weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₁_c hE₁ hv1p_sm hgp_sm
          (wkbQuasimode_eq_bdryTrace_on_bdry A₁ hL (x₀ := x₀) (ξ := ξ) ρ₁ hr₀ hr₀L 2 hs hs0' hs1')
        have hu1m_eq :=
          weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₁_c hE₁ hv1m_sm hgm_sm
          (wkbQuasimode_eq_bdryTrace_on_bdry A₁ hL (x₀ := x₀) (ξ := -ξ) ρ₁ hr₀ hr₀L 2 hs hs0' hs1')
        have hu2p_eq :=
          weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₂_c hE₂ hv2p_sm hgp_sm
          (wkbQuasimode_eq_bdryTrace_on_bdry A₂ hL (x₀ := x₀) (ξ := ξ) ρ₂ hr₀ hr₀L 2 hs hs0' hs1')
        have hu2m_eq :=
          weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₂_c hE₂ hv2m_sm hgm_sm
          (wkbQuasimode_eq_bdryTrace_on_bdry A₂ hL (x₀ := x₀) (ξ := -ξ) ρ₂ hr₀ hr₀L 2 hs hs0' hs1')
        have hen_eq := hasEqualWeakH1AnisoDtN_energy_eq_C hL hc_min hA₁_c hA₂_c hE₁ hE₂ hdtn
          hgp_sm hgm_sm
        rw [← hu1p_eq, ← hu1m_eq, ← hu2p_eq, ← hu2m_eq] at hen_eq
        set Eu := h1AnisoBilinC L A₁
          (weakAnisoDirichletLiftC hL hc_min hA₁_c hE₁
            (embH1C L hL _ (hv1m_sm.of_le (by norm_num))))
          (weakAnisoDirichletLiftC hL hc_min hA₁_c hE₁
            (embH1C L hL _ (hv1p_sm.of_le (by norm_num))))
        set Eu2 := h1AnisoBilinC L A₂
          (weakAnisoDirichletLiftC hL hc_min hA₂_c hE₂
            (embH1C L hL _ (hv2m_sm.of_le (by norm_num))))
          (weakAnisoDirichletLiftC hL hc_min hA₂_c hE₂
            (embH1C L hL _ (hv2p_sm.of_le (by norm_num))))
        set Ev1 : ℂ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₁ x i j * dirDeriv b3 i (wkbQuasimode A₁ L x₀ (-ξ) ρ₁ r₀ hr₀ 2 s) x *
            dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₁ r₀ hr₀ 2 s) x
        set Ev2 : ℂ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₂ x i j * dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₂ r₀ hr₀ 2 s) x *
            dirDeriv b3 j (wkbQuasimode A₂ L x₀ ξ ρ₂ r₀ hr₀ 2 s) x
        have hpert1 := aniso_bilinear_perturbation_bound_H1 hL hc_min (le_max_right C_max 0)
          (fun i j => (hA₁ i j).of_le (by simp)) (fun i j => (hA₁ i j).of_le (by simp))
          hA₁_c hE₁ hE₁ (fun x _ i j => hM_ell hE₁ x i j)
          hv1p_sm hv1m_sm hG1p_nn hG1m_nn (by positivity) (by positivity)
          (hG1p s hs hss) (hG1m s hs hss) (hR1p s hs hss) (hR1m s hs hss)
        have hpert2 := aniso_bilinear_perturbation_bound_H1 hL hc_min (le_max_right C_max 0)
          (fun i j => (hA₂ i j).of_le (by simp)) (fun i j => (hA₂ i j).of_le (by simp))
          hA₂_c hE₂ hE₂ (fun x _ i j => hM_ell hE₂ x i j)
          hv2p_sm hv2m_sm hG2p_nn hG2m_nn (by positivity) (by positivity)
          (hG2p s hs hss) (hG2m s hs hss) (hR2p s hs hss) (hR2m s hs hss)
        have hsq_pull : ∀ R : ℝ, 0 ≤ R →
            Real.sqrt (κ * (R * s ^ (2 * (2 - 1)))) = Real.sqrt (κ * R) * s := fun R hR => by
          rw [show κ * (R * s ^ (2 * (2 - 1))) = (κ * R) * s ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
        have hs2 : s * s ≤ s := by nlinarith only [hs, hs1]
        have hp1_s : ‖Eu - Ev1‖ ≤ CP1 * s := by
          refine hpert1.trans ?_
          rw [hsq_pull R1m hR1m_nn, hsq_pull R1p hR1p_nn]
          have hcoef : 0 ≤ 3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p)) := by positivity
          have hlast : 3 * M_A * (Real.sqrt (κ * R1m) * s * (Real.sqrt (κ * R1p) * s)) ≤
              3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p)) * s := by
            have hrew : 3 * M_A * (Real.sqrt (κ * R1m) * s * (Real.sqrt (κ * R1p) * s)) =
                (3 * M_A * (Real.sqrt (κ * R1m) * Real.sqrt (κ * R1p))) * (s * s) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_left hs2 hcoef
          dsimp only [CP1]; linarith
        have hp2_s : ‖Eu2 - Ev2‖ ≤ CP2 * s := by
          refine hpert2.trans ?_
          rw [hsq_pull R2m hR2m_nn, hsq_pull R2p hR2p_nn]
          have hcoef : 0 ≤ 3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p)) := by positivity
          have hlast : 3 * M_A * (Real.sqrt (κ * R2m) * s * (Real.sqrt (κ * R2p) * s)) ≤
              3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p)) * s := by
            have hrew : 3 * M_A * (Real.sqrt (κ * R2m) * s * (Real.sqrt (κ * R2p) * s)) =
                (3 * M_A * (Real.sqrt (κ * R2m) * Real.sqrt (κ * R2p))) * (s * s) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_left hs2 hcoef
          dsimp only [CP2]; linarith
        have has1 : ‖Ev1 - L1‖ ≤ CA1 * s := by
          have h := hCA1 s hs hss; simpa [iterDirDerivR, L1, Q1, Ev1] using h
        have has2 : ‖Ev2 - L2‖ ≤ CA2 * s := by
          have h := hCA2 s hs hss; simpa [iterDirDerivR, L2, Q2, Ev2] using h
        have hdecomp : L1 - L2 = -(Ev1 - L1) - (Eu - Ev1) + (Eu2 - Ev2) + (Ev2 - L2) := by
          rw [← hen_eq]; ring
        rw [hdecomp]
        have h12 : ‖-(Ev1 - L1) - (Eu - Ev1)‖ ≤ CA1 * s + CP1 * s :=
          (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add has1 hp1_s)
        have h123 : ‖-(Ev1 - L1) - (Eu - Ev1) + (Eu2 - Ev2)‖ ≤
            CA1 * s + CP1 * s + CP2 * s :=
          (norm_add_le _ _).trans (add_le_add h12 hp2_s)
        have htri : ‖-(Ev1 - L1) - (Eu - Ev1) + (Eu2 - Ev2) + (Ev2 - L2)‖ ≤
            CA1 * s + CP1 * s + CP2 * s + CA2 * s :=
          (norm_add_le _ _).trans (add_le_add h123 has2)
        linarith
    have hL_re := congrArg Complex.re hL_eq
    simp only [L1, L2, Complex.ofReal_re, pow_one] at hL_re
    have h1_simp : chiIntegral2D / (2 * ρ₁) * (Q1 + A₁ p₀ 2 2 * ρ₁ ^ 2) =
        chiIntegral2D * (A₁ p₀ 2 2 * ρ₁) := by
      rw [← heik1]; field_simp [hρ₁.ne']; ring
    have h2_simp : chiIntegral2D / (2 * ρ₂) * (Q2 + A₂ p₀ 2 2 * ρ₂ ^ 2) =
        chiIntegral2D * (A₂ p₀ 2 2 * ρ₂) := by
      rw [← heik2]; field_simp [hρ₂.ne']; ring
    rw [h1_simp, h2_simp] at hL_re
    have hprod_eq : A₁ p₀ 2 2 * ρ₁ = A₂ p₀ 2 2 * ρ₂ :=
      mul_left_cancel₀ chiIntegral2D_pos.ne' hL_re
    have hsq := congrArg (fun x : ℝ => x ^ 2) hprod_eq
    have h1s : (A₁ p₀ 2 2 * ρ₁) ^ 2 = A₁ p₀ 2 2 * Q1 := by rw [mul_pow, ← heik1]; ring
    have h2s : (A₂ p₀ 2 2 * ρ₂) ^ 2 = A₂ p₀ 2 2 * Q2 := by rw [mul_pow, ← heik2]; ring
    rw [h1s, h2s] at hsq; exact hsq
  have he0_ne : e2 0 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 0) h; simp at this
  have he1_ne : e2 1 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 1) h; simp at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 0) h; simp at this
  have hq0 := hquad_eq (e2 0) he0_ne
  have hq1 := hquad_eq (e2 1) he1_ne
  have hq01 := hquad_eq (e2 0 + e2 1) he01_ne
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, hc0, hc1, PiLp.add_apply, e2_apply_00, e2_apply_01, e2_apply_10,
    e2_apply_11, mul_one, mul_zero, add_zero, zero_add] at hq0 hq1 hq01
  have hs1 : A₁ p₀ 1 0 = A₁ p₀ 0 1 := by
    have := congrFun (congrFun (hE₁ p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
  have hs2 : A₂ p₀ 1 0 = A₂ p₀ 0 1 := by
    have := congrFun (congrFun (hE₂ p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
  have h01_eq : A₁ p₀ 2 2 * A₁ p₀ 0 1 = A₂ p₀ 2 2 * A₂ p₀ 0 1 := by
    rw [hs1, hs2] at hq01; linarith
  obtain ⟨h1_02, h1_12, h1_20, h1_21, hdet1⟩ := hBNG₁ p₀ (Metric.mem_ball_self hr_g)
  obtain ⟨h2_02, h2_12, h2_20, h2_21, hdet2⟩ := hBNG₂ p₀ (Metric.mem_ball_self hr_g)
  have h22_sq : (A₁ p₀ 2 2) ^ 2 = (A₂ p₀ 2 2) ^ 2 := by
    calc (A₁ p₀ 2 2) ^ 2 = (A₁ p₀ 2 2 * A₁ p₀ 0 0) * (A₁ p₀ 2 2 * A₁ p₀ 1 1) -
            (A₁ p₀ 2 2 * A₁ p₀ 0 1) ^ 2 := by linear_combination (A₁ p₀ 2 2) ^ 2 * (-hdet1)
      _ = (A₂ p₀ 2 2 * A₂ p₀ 0 0) * (A₂ p₀ 2 2 * A₂ p₀ 1 1) -
            (A₂ p₀ 2 2 * A₂ p₀ 0 1) ^ 2 := by rw [hq0, hq1, h01_eq]
      _ = (A₂ p₀ 2 2) ^ 2 := by linear_combination (A₂ p₀ 2 2) ^ 2 * hdet2
  have h22_eq : A₁ p₀ 2 2 = A₂ p₀ 2 2 := by nlinarith only [h22_sq, hA1_22, hA2_22]
  have h00_eq : A₁ p₀ 0 0 = A₂ p₀ 0 0 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq0)
  have h11_eq : A₁ p₀ 1 1 = A₂ p₀ 1 1 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq1)
  have h01_eq' : A₁ p₀ 0 1 = A₂ p₀ 0 1 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at h01_eq)
  ext i j; fin_cases i <;> fin_cases j <;> simp_all

/-- **Non-Vacuous `H¹(Q_L)` Inductive Step (`m ≥ 1`): `m`-th Normal Derivative Determination:**
directly upgrades `aniso_bdry_normal_deriv_step_3D` (PR #935) to `HasEqualWeakH1AnisoDtN`. -/
theorem aniso_bdry_normal_deriv_step_3D_H1 {L c_min C_max r_g δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g) (hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂)
    {m : ℕ} (hm : 1 ≤ m)
    (hprev : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 k (fun x => A₂ x i j) (pt3 x' (-L / 2))) :
    ∀ i j : Fin 3,
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x₀ (-L / 2)) =
        iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hA₁_c : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j) := fun i j => (hA₁ i j).continuous
  have hA₂_c : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j) := fun i j => (hA₂ i j).continuous
  let B : AnisoMatR 3 := fun x => A₁ x - A₂ x
  have hB : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j) := fun i j =>
    (hA₁ i j).sub (hA₂ i j)
  have hB_iter : ∀ (k : ℕ) (i j : Fin 3) (q : R3),
      iterDirDerivR 2 k (fun x => B x i j) q =
        iterDirDerivR 2 k (fun x => A₁ x i j) q - iterDirDerivR 2 k (fun x => A₂ x i j) q := by
    intro k i j q
    have hline : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 := iteratedDeriv_comp_line 2 k (hB i j) q 0
    have h2 := iteratedDeriv_comp_line 2 k (hA₁ i j) q 0
    have h3 := iteratedDeriv_comp_line 2 k (hA₂ i j) q 0
    simp only [zero_smul, add_zero] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
    exact iteratedDeriv_fun_sub (((hA₁ i j).comp hline).contDiffAt.of_le (by simp))
      (((hA₂ i j).comp hline).contDiffAt.of_le (by simp))
  have hB_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => B x i j) (pt3 x' (-L / 2)) = 0 := fun x' hx' k hk i j => by
    rw [hB_iter, hprev x' hx' k hk i j, sub_self]
  have hA12_eq : A₁ p₀ = A₂ p₀ := by
    ext i j; exact hprev x₀ (Metric.mem_ball_self hδ) 0 (by omega) i j
  have hA22_pos : 0 < A₁ p₀ 2 2 := by
    have h := (hE₁ p₀).2 (fun i : Fin 3 => if i = 2 then 1 else 0)
    have hsum : (∑ i : Fin 3, (if i = (2 : Fin 3) then (1 : ℝ) else 0) ^ 2) = 1 := by simp
    have hdot : dotProduct (fun i : Fin 3 => if i = 2 then 1 else 0)
        ((A₁ p₀).mulVec (fun i : Fin 3 => if i = 2 then 1 else 0)) = A₁ p₀ 2 2 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hsum, hdot] at h; linarith [h.1]
  have hA2_22_ne : A₂ p₀ 2 2 ≠ 0 := by rw [← hA12_eq]; exact hA22_pos.ne'
  have hQB_zero : ∀ ξ : R2, ξ ≠ 0 →
      (∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        (iterDirDerivR 2 m (fun x => B x 2 2) p₀ / A₁ p₀ 2 2) *
          (∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β) = 0 := by
    intro ξ hξ
    set Q1 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β
    have hQ1 : 0 < Q1 := by
      let v : Fin 3 → ℝ := ![ξ 0, ξ 1, 0]
      have h := (hE₁ p₀).2 v
      have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
        simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        exact hξ (by ext j; fin_cases j <;> simp [h0, h1])
      have hdot : dotProduct v ((A₁ p₀).mulVec v) = Q1 := by
        simp [Q1, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, v]; ring
      rw [hdot] at h; nlinarith only [h.1, hv_pos, hc_min]
    set ρ₀ : ℝ := Real.sqrt (Q1 / A₁ p₀ 2 2)
    have hρ₀ : 0 < ρ₀ := Real.sqrt_pos.mpr (div_pos hQ1 hA22_pos)
    have heik1 : A₁ p₀ 2 2 * ρ₀ ^ 2 = Q1 := by
      dsimp only [ρ₀]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA22_pos.le)]; field_simp [hA22_pos.ne']
    have heik2_neg : A₂ p₀ 2 2 * ρ₀ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [← hA12_eq, heik1]; dsimp only [Q1]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    set K : ℕ := 2 * m + 2
    set r₀ : ℝ := min (r_g / 2) (L / 2)
    have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set s_max : ℝ := min 1 (min δ (min (r_g / 2) (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|))))
    have hs_max : 0 < s_max :=
      lt_min zero_lt_one (lt_min hδ (lt_min (by positivity) (lt_min (by linarith) (by linarith))))
    have hs_le1 : s_max ≤ 1 := min_le_left _ _
    have hs_δ : s_max / 2 < δ := by
      have : s_max ≤ δ := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hs_rg : s_max / 2 + r₀ < r_g := by
      have h1 : s_max ≤ r_g / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : r₀ ≤ r_g / 2 := min_le_left _ _; linarith
    have hs_box0 : s_max / 2 < L / 2 - |x₀ 0| := by
      have : s_max ≤ L / 2 - |x₀ 0| := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have hs_box1 : s_max / 2 < L / 2 - |x₀ 1| := by
      have : s_max ≤ L / 2 - |x₀ 1| := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    obtain ⟨C_as, hCas_nn, hCas⟩ := wkb_bilinear_asymptotic_bound (A₁ := A₁) (A₂ := A₂) (B := B)
      hB hL hρ₀ hr₀ hδ hr₀L (fun x hx => by
        obtain ⟨a1, b1, c1, d1, _⟩ := hBNG₁ x hx
        obtain ⟨a2, b2, c2, d2, _⟩ := hBNG₂ x hx
        exact ⟨by simp [B, a1, a2], by simp [B, b1, b2], by simp [B, c1, c2], by simp [B, d1, d2]⟩)
      m K hB_van hs_le1 hs_δ hs_rg hs_box0 hs_box1
    obtain ⟨G1, hG1_nn, hG1⟩ :=
      wkbQuasimode_H1_uniform_bound A₁ hL hρ₀ hr₀ K hs_le1 hs_box0 hs_box1
    obtain ⟨G2, hG2_nn, hG2⟩ :=
      wkbQuasimode_H1_uniform_bound A₂ hL hρ₀ hr₀ K hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨R1, hR1_nn, hR1⟩ := wkbQuasimode_L2_residual hA₁ hL hρ₀ hr₀ hA22_pos.ne' hBNG₁ heik1
      (by omega : 1 ≤ K) hs_le1 hs_rg hs_box0 hs_box1
    obtain ⟨R2, hR2_nn, hR2⟩ := wkbQuasimode_L2_residual hA₂ hL hρ₀ hr₀ hA2_22_ne hBNG₂ heik2_neg
      (by omega : 1 ≤ K) hs_le1 hs_rg hs_box0 hs_box1
    set M_B : ℝ := 2 * max C_max 0
    have hMB_nn : 0 ≤ M_B := by positivity
    have hMB : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B := fun x _ i j => by
      have h1 := ((abs_entry_le_of_isAnisoElliptic hc_min hE₁).2 x i j).trans (le_max_left C_max 0)
      have h2 := ((abs_entry_le_of_isAnisoElliptic hc_min hE₂).2 x i j).trans (le_max_left C_max 0)
      have hsub : |A₁ x i j - A₂ x i j| ≤ |A₁ x i j| + |A₂ x i j| := abs_sub _ _
      change |A₁ x i j - A₂ x i j| ≤ 2 * max C_max 0
      linarith
    set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
    set CP : ℝ := 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt G1 +
      Real.sqrt G2 * Real.sqrt (κ * R1) + Real.sqrt (κ * R2) * Real.sqrt (κ * R1))
    set L_val : ℂ := (((chiIntegral2D / (2 * ρ₀) ^ (m + 1) *
      ((∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2) : ℝ)) : ℂ)
    have hL0 : L_val = 0 := eq_of_norm_sub_le_mul_s hs_max (by positivity : 0 ≤ C_as + CP)
      fun s hs hss => by
        have hs1 : s ≤ 1 := hss.trans hs_le1
        have hgp_sm : ContDiff ℝ 2 (wkbBdryTrace L x₀ ξ r₀ hr₀ s) :=
          (contDiff_wkbBdryTrace L x₀ ξ r₀ hr₀ s).of_le (by simp)
        have hgm_sm : ContDiff ℝ 2 (wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s) :=
          (contDiff_wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s).of_le (by simp)
        have hv1_sm : ContDiff ℝ 2 (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) :=
          (contDiff_wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s).of_le (by simp)
        have hv2_sm : ContDiff ℝ 2 (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) :=
          (contDiff_wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s).of_le (by simp)
        have hs0' : s / 2 < L / 2 - |x₀ 0| := by linarith
        have hs1' : s / 2 < L / 2 - |x₀ 1| := by linarith
        have hu1_eq := weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₁_c hE₁ hv1_sm hgp_sm
          (wkbQuasimode_eq_bdryTrace_on_bdry A₁ hL (x₀ := x₀) (ξ := ξ) ρ₀ hr₀ hr₀L K hs hs0' hs1')
        have hu2_eq := weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₂_c hE₂ hv2_sm hgm_sm
          (wkbQuasimode_eq_bdryTrace_on_bdry A₂ hL (x₀ := x₀) (ξ := -ξ) ρ₀ hr₀ hr₀L K hs hs0' hs1')
        have hal0 := hasEqualWeakH1AnisoDtN_alessandrini_zero_C hL hc_min hA₁_c hA₂_c hE₁ hE₂ hdtn
          hgp_sm hgm_sm
        rw [← hu1_eq, ← hu2_eq] at hal0
        have hpert := aniso_bilinear_perturbation_bound_H1 hL hc_min hMB_nn
          (fun i j => (hA₁ i j).of_le (by simp)) (fun i j => (hA₂ i j).of_le (by simp))
          (fun i j => (hB i j).continuous) hE₁ hE₂ hMB
          hv1_sm hv2_sm hG1_nn hG2_nn (by positivity) (by positivity)
          (hG1 s hs hss) (hG2 s hs hss) (hR1 s hs hss) (hR2 s hs hss)
        change ‖h1AnisoBilinC L (fun x => A₁ x - A₂ x) _ _ - _‖ ≤ _ at hpert
        rw [hal0, zero_sub, norm_neg] at hpert
        have hsq_pull : ∀ R : ℝ, 0 ≤ R →
            Real.sqrt (κ * (R * s ^ (2 * (K - 1)))) = Real.sqrt (κ * R) * s ^ (2 * m + 1) :=
          fun R hR => by
            have hexp : 2 * (K - 1) = (2 * m + 1) * 2 := by dsimp [K]; omega
            rw [hexp, pow_mul, show κ * (R * (s ^ (2 * m + 1)) ^ 2) =
              (κ * R) * (s ^ (2 * m + 1)) ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hs.le _)]
        set X : ℂ := (((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
          (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC B x i j *
              dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
              dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x)
        have hp_bd : ‖X‖ ≤ CP * s := by
          dsimp only [X]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs _)]
          rw [hsq_pull R1 hR1_nn, hsq_pull R2 hR2_nn] at hpert
          have hs_sq : s ^ (2 * m + 1) * s ^ (2 * m + 1) ≤ s ^ (2 * m + 1) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one hs.le hs1 (by omega)
          have hpert2 : ‖∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC B x i j *
                dirDeriv b3 i (wkbQuasimode A₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
                dirDeriv b3 j (wkbQuasimode A₁ L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ≤
              CP * s ^ (2 * m + 1) := by
            refine hpert.trans ?_
            have hcoef_nn : 0 ≤ 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) := by positivity
            have hle_last : 3 * M_B * (Real.sqrt (κ * R2) * s ^ (2 * m + 1) *
                (Real.sqrt (κ * R1) * s ^ (2 * m + 1))) ≤
                3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) * s ^ (2 * m + 1) := by
              have hrew : 3 * M_B * (Real.sqrt (κ * R2) * s ^ (2 * m + 1) *
                  (Real.sqrt (κ * R1) * s ^ (2 * m + 1))) =
                  (3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1))) *
                    (s ^ (2 * m + 1) * s ^ (2 * m + 1)) := by ring
              rw [hrew]; exact mul_le_mul_of_nonneg_left hs_sq hcoef_nn
            dsimp only [CP]; linarith
          calc _ ≤ (s ^ (2 * m))⁻¹ * (CP * s ^ (2 * m + 1)) :=
                mul_le_mul_of_nonneg_left hpert2 (by positivity)
            _ = CP * s := by
                have hs0 : s ≠ 0 := hs.ne'; rw [pow_succ]; field_simp [hs0]
        have has : ‖X - L_val‖ ≤ C_as * s := hCas s hs hss
        rw [sub_zero]
        have htri : ‖L_val‖ ≤ ‖X‖ + ‖X - L_val‖ := by
          simpa [sub_sub_cancel] using norm_sub_le X (X - L_val)
        linarith
    have hL_re := congrArg Complex.re hL0
    simp only [L_val, Complex.ofReal_re, Complex.zero_re] at hL_re
    have hfac_pos : 0 < chiIntegral2D / (2 * ρ₀) ^ (m + 1) :=
      div_pos chiIntegral2D_pos (pow_pos (by positivity) _)
    have hq0 : (∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2 = 0 :=
      (mul_eq_zero.mp hL_re).resolve_left hfac_pos.ne'
    have hρ2 : ρ₀ ^ 2 = Q1 / A₁ p₀ 2 2 := by
      dsimp only [ρ₀]; exact Real.sq_sqrt (div_nonneg hQ1.le hA22_pos.le)
    rw [hρ2] at hq0
    exact hq0.symm ▸ (by dsimp only [Q1]; ring)
  set lam : ℝ := iterDirDerivR 2 m (fun x => B x 2 2) p₀ / A₁ p₀ 2 2
  have he0_ne : e2 0 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 0) h; simp at this
  have he1_ne : e2 1 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 1) h; simp at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 0) h; simp at this
  have h00 := hQB_zero (e2 0) he0_ne
  have h11 := hQB_zero (e2 1) he1_ne
  have h01 := hQB_zero (e2 0 + e2 1) he01_ne
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, hc0, hc1, PiLp.add_apply, e2_apply_00, e2_apply_01, e2_apply_10,
    e2_apply_11, mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
  have hBsym : iterDirDerivR 2 m (fun x => B x 1 0) p₀ =
      iterDirDerivR 2 m (fun x => B x 0 1) p₀ := by
    have hfn : (fun x : R3 => B x 1 0) = fun x => B x 0 1 := funext fun x => by
      have s1 := congrFun (congrFun (hE₁ x).1 0) 1
      have s2 := congrFun (congrFun (hE₂ x).1 0) 1
      simp only [Matrix.transpose_apply] at s1 s2; simp [B, s1, s2]
    rw [hfn]
  have hAsym : A₁ p₀ 1 0 = A₁ p₀ 0 1 := by
    have := congrFun (congrFun (hE₁ p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
  have hdB00 : iterDirDerivR 2 m (fun x => B x 0 0) p₀ = -lam * A₁ p₀ 0 0 := by
    dsimp only [lam]; linarith
  have hdB11 : iterDirDerivR 2 m (fun x => B x 1 1) p₀ = -lam * A₁ p₀ 1 1 := by
    dsimp only [lam]; linarith
  have hdB01 : iterDirDerivR 2 m (fun x => B x 0 1) p₀ = -lam * A₁ p₀ 0 1 := by
    rw [hBsym, hAsym] at h01; dsimp only [lam]; linarith
  let φ : ℝ → R3 := fun τ => p₀ + τ • b3 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hdet_ev : (fun τ => A₁ (φ τ) 0 0 * A₁ (φ τ) 1 1 - A₁ (φ τ) 0 1 * A₁ (φ τ) 0 1) =ᶠ[𝓝 0]
      (fun τ => A₂ (φ τ) 0 0 * A₂ (φ τ) 1 1 - A₂ (φ τ) 0 1 * A₂ (φ τ) 0 1) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_g)] with τ hτ
    have hmem : φ τ ∈ Metric.ball p₀ r_g := by
      rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
      simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
      simpa using hτ
    obtain ⟨_, _, _, _, hd1⟩ := hBNG₁ (φ τ) hmem
    obtain ⟨_, _, _, _, hd2⟩ := hBNG₂ (φ τ) hmem
    linarith [sq (A₁ (φ τ) 0 1), sq (A₂ (φ τ) 0 1)]
  have hdet_m := hdet_ev.iteratedDeriv_eq m
  have hlt_eq : ∀ i j : Fin 3, ∀ k < m,
      iteratedDeriv k (fun τ => A₁ (φ τ) i j) 0 = iteratedDeriv k (fun τ => A₂ (φ τ) i j) 0 := by
    intro i j k hk
    rw [iteratedDeriv_comp_line 2 k (hA₁ i j) p₀ 0, iteratedDeriv_comp_line 2 k (hA₂ i j) p₀ 0,
      zero_smul, add_zero]
    exact hprev x₀ (Metric.mem_ball_self hδ) k hk i j
  have hf1_00 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 0 0) := (hA₁ 0 0).comp hφ
  have hf1_11 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 1 1) := (hA₁ 1 1).comp hφ
  have hf1_01 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 0 1) := (hA₁ 0 1).comp hφ
  have hf2_00 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 0 0) := (hA₂ 0 0).comp hφ
  have hf2_11 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 1 1) := (hA₂ 1 1).comp hφ
  have hf2_01 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 0 1) := (hA₂ 0 1).comp hφ
  have hsub_0011 := iteratedDeriv_mul_sub_of_lt_eq_h1 hf1_00 hf2_00 hf1_11 hf2_11
    hm (hlt_eq 0 0) (hlt_eq 1 1)
  have hsub_0101 := iteratedDeriv_mul_sub_of_lt_eq_h1 hf1_01 hf2_01 hf1_01 hf2_01
    hm (hlt_eq 0 1) (hlt_eq 0 1)
  have hdiff0 : (iteratedDeriv m (fun τ => A₁ (φ τ) 0 0 * A₁ (φ τ) 1 1) 0 -
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 0 * A₂ (φ τ) 1 1) 0) -
      (iteratedDeriv m (fun τ => A₁ (φ τ) 0 1 * A₁ (φ τ) 0 1) 0 -
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 1 * A₂ (φ τ) 0 1) 0) = 0 := by
    rw [iteratedDeriv_fun_sub ((hf1_00.mul hf1_11).contDiffAt.of_le (by simp))
        ((hf1_01.mul hf1_01).contDiffAt.of_le (by simp)),
      iteratedDeriv_fun_sub ((hf2_00.mul hf2_11).contDiffAt.of_le (by simp))
        ((hf2_01.mul hf2_01).contDiffAt.of_le (by simp))] at hdet_m
    linarith
  rw [hsub_0011, hsub_0101] at hdiff0
  have hlink : ∀ i j : Fin 3,
      iteratedDeriv m (fun τ => A₁ (φ τ) i j) 0 - iteratedDeriv m (fun τ => A₂ (φ τ) i j) 0 =
        iterDirDerivR 2 m (fun x => B x i j) p₀ := fun i j => by
    rw [iteratedDeriv_comp_line 2 m (hA₁ i j) p₀ 0, iteratedDeriv_comp_line 2 m (hA₂ i j) p₀ 0,
      zero_smul, add_zero, hB_iter]
  simp only [hlink, φ, zero_smul, add_zero, hdB00, hdB11, hdB01] at hdiff0
  obtain ⟨_, _, _, _, hdet1⟩ := hBNG₁ p₀ (Metric.mem_ball_self hr_g)
  have hlam0 : lam = 0 := by
    have : -2 * lam * (A₁ p₀ 0 0 * A₁ p₀ 1 1 - A₁ p₀ 0 1 ^ 2) = 0 := by linarith
    rw [hdet1, mul_one] at this; linarith
  have hdB22 : iterDirDerivR 2 m (fun x => B x 2 2) p₀ = 0 := by
    dsimp only [lam] at hlam0
    exact (div_eq_zero_iff.mp hlam0).resolve_right hA22_pos.ne'
  have hdB_off : ∀ (i j : Fin 3), (∀ x ∈ Metric.ball p₀ r_g, B x i j = 0) →
      iterDirDerivR 2 m (fun x => B x i j) p₀ = 0 := fun i j h0 => by
    have hev : (fun τ => B (φ τ) i j) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_g)] with τ hτ
      have hmem : φ τ ∈ Metric.ball p₀ r_g := by
        rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
        simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
        simpa using hτ
      exact h0 (φ τ) hmem
    have h1 := iteratedDeriv_comp_line 2 m (hB i j) p₀ 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1, hev.iteratedDeriv_eq m, iteratedDeriv_const]; split_ifs <;> rfl
  have hB0 : ∀ i j : Fin 3, iterDirDerivR 2 m (fun x => B x i j) p₀ = 0 := fun i j => by
    fin_cases i <;> fin_cases j
    · change iterDirDerivR 2 m (fun x => B x 0 0) p₀ = 0; rw [hdB00, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 0 1) p₀ = 0; rw [hdB01, hlam0]; ring
    · exact hdB_off 0 2 fun x hx => by
        obtain ⟨a1, _, _, _, _⟩ := hBNG₁ x hx
        obtain ⟨a2, _, _, _, _⟩ := hBNG₂ x hx; simp [B, a1, a2]
    · change iterDirDerivR 2 m (fun x => B x 1 0) p₀ = 0; rw [hBsym, hdB01, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 1 1) p₀ = 0; rw [hdB11, hlam0]; ring
    · exact hdB_off 1 2 fun x hx => by
        obtain ⟨_, a1, _, _, _⟩ := hBNG₁ x hx
        obtain ⟨_, a2, _, _, _⟩ := hBNG₂ x hx; simp [B, a1, a2]
    · exact hdB_off 2 0 fun x hx => by
        obtain ⟨_, _, a1, _, _⟩ := hBNG₁ x hx
        obtain ⟨_, _, a2, _, _⟩ := hBNG₂ x hx; simp [B, a1, a2]
    · exact hdB_off 2 1 fun x hx => by
        obtain ⟨_, _, _, a1, _⟩ := hBNG₁ x hx
        obtain ⟨_, _, _, a2, _⟩ := hBNG₂ x hx; simp [B, a1, a2]
    · exact hdB22
  intro i j
  have h := hB0 i j
  rw [hB_iter] at h; linarith

/-- **Non-Vacuous `H¹(Q_L)` Full Infinite Normal-Jet Boundary Determination (`∀ m : ℕ`):** -/
theorem aniso_full_boundary_jet_determination_3D_H1 {L c_min C_max r_g δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (_hδ : 0 < δ) (hδrg : δ < r_g)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) :
    ∀ (m : ℕ), ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x' hx'
    have hdx' : ‖x' - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
    have hrg' : 0 < r_g - δ := by linarith
    have hsub_rg : Metric.ball (pt3 x' (-L / 2)) (r_g - δ) ⊆ Metric.ball (pt3 x₀ (-L / 2)) r_g := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have h1 := norm_pt3_sub_le x' x₀ (-L / 2) (-L / 2)
      rw [sub_self, abs_zero, add_zero] at h1
      have htri : ‖z - pt3 x₀ (-L / 2)‖ ≤
          ‖z - pt3 x' (-L / 2)‖ + ‖pt3 x' (-L / 2) - pt3 x₀ (-L / 2)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - pt3 x' (-L / 2))
          (pt3 x' (-L / 2) - pt3 x₀ (-L / 2))
      linarith
    have hBNG1' : IsBdryNormalGauge (Metric.ball (pt3 x' (-L / 2)) (r_g - δ)) A₁ :=
      fun z hz => hBNG₁ z (hsub_rg hz)
    have hBNG2' : IsBdryNormalGauge (Metric.ball (pt3 x' (-L / 2)) (r_g - δ)) A₂ :=
      fun z hz => hBNG₂ z (hsub_rg hz)
    have hx'0 : |x' 0| < L / 2 := by
      have h0 : |x' 0 - x₀ 0| ≤ ‖x' - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 0
      have htri : |x' 0| ≤ |x' 0 - x₀ 0| + |x₀ 0| := by
        simpa [sub_add_cancel] using abs_add_le (x' 0 - x₀ 0) (x₀ 0)
      linarith
    have hx'1 : |x' 1| < L / 2 := by
      have h1 : |x' 1 - x₀ 1| ≤ ‖x' - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 1
      have htri : |x' 1| ≤ |x' 1 - x₀ 1| + |x₀ 1| := by
        simpa [sub_add_cancel] using abs_add_le (x' 1 - x₀ 1) (x₀ 1)
      linarith
    cases m with
    | zero =>
      have heq := aniso_bdry_value_determination_3D_H1 hL hc_min hrg' hA₁ hA₂ hE₁ hE₂ hx'0 hx'1
        hBNG1' hBNG2' hdtn
      intro i j; exact congrFun (congrFun heq i) j
    | succ m =>
      set δ' : ℝ := δ - ‖x' - x₀‖
      have hδ' : 0 < δ' := by linarith
      have hsub_δ : Metric.ball x' δ' ⊆ Metric.ball x₀ δ := fun y hy => by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have htri : ‖y - x₀‖ ≤ ‖y - x'‖ + ‖x' - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - x') (x' - x₀)
        linarith
      exact aniso_bdry_normal_deriv_step_3D_H1 hL hc_min hrg' hδ' hA₁ hA₂ hE₁ hE₂ hx'0 hx'1
        hBNG1' hBNG2' hdtn (Nat.succ_le_succ (Nat.zero_le m))
        (fun y hy k hk => ih k hk y (hsub_δ hy))

/-- **Non-Vacuous `H¹(Q_L)` Global Real-Analytic 3D Anisotropic Calderón Uniqueness in Boundary
Normal Gauge (Lee–Uhlmann 1989 / Kohn–Vogelius 1984):**
directly upgrades `real_analytic_anisotropic_calderon_bdryNormal_3D` (PR #935) to
`HasEqualWeakH1AnisoDtN`. -/
theorem real_analytic_anisotropic_calderon_bdryNormal_3D_H1 {L c_min C_max r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁_sm i j).continuous)
      (fun i j => (hA₂_sm i j).continuous) hE₁ hE₂) :
    ∀ x ∈ U, A₁ x = A₂ x := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set δ : ℝ := min (r_g / 2) (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδrg : δ < r_g := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx0δ : |x₀ 0| + δ < L / 2 := by
    have : δ ≤ (L / 2 - |x₀ 0|) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hx1δ : |x₀ 1| + δ < L / 2 := by
    have : δ ≤ (L / 2 - |x₀ 1|) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hjet := aniso_full_boundary_jet_determination_3D_H1 hL hc_min hδ hδrg hA₁_sm hA₂_sm hE₁ hE₂
    hx0δ hx1δ hBNG₁ hBNG₂ hdtn
  have hp0_mem : p₀ ∈ U := hball_sub (Metric.mem_ball_self hr_g)
  have hentry : ∀ (i j : Fin 3), ∀ x ∈ U, A₁ x i j = A₂ x i j := fun i j => by
    let D : R3 → ℝ := fun x => A₁ x i j - A₂ x i j
    have hD_an : AnalyticOnNhd ℝ D U := (hA₁_an i j).sub (hA₂_an i j)
    set R0 : ℝ := δ / 2
    have hR0 : 0 < R0 := by positivity
    have hD_ev : D =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hproj_lt : ‖proj2 z - x₀‖ < δ := by
        have hsq : ‖proj2 z - x₀‖ ^ 2 ≤ ‖z - p₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, proj2_apply_0,
            proj2_apply_1, p₀, pt3_apply_0, pt3_apply_1, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z 2 - pt3 x₀ (-L / 2) 2)]
        have hle : ‖proj2 z - x₀‖ ≤ ‖z - p₀‖ := by
          nlinarith only [hsq, norm_nonneg (proj2 z - x₀), norm_nonneg (z - p₀)]
        dsimp only [R0] at hz; linarith
      have hτ_lt : |z 2 + L / 2| < R0 := by
        have hle := PiLp.norm_apply_le (z - p₀) 2
        simp only [PiLp.sub_apply, p₀, pt3_apply_2, Real.norm_eq_abs] at hle
        have hrew : z 2 - (-L / 2) = z 2 + L / 2 := by ring
        rw [hrew] at hle; linarith
      let q : R3 := pt3 (proj2 z) (-L / 2)
      let g : ℝ → ℝ := fun τ => D (q + τ • b3 2)
      have hline_an : ∀ τ : ℝ, AnalyticAt ℝ (fun t : ℝ => q + t • b3 2) τ := fun τ =>
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hg_an : AnalyticOnNhd ℝ g (Set.Ioo (-R0) R0) := fun τ hτ => by
        have hmem : q + τ • b3 2 ∈ Metric.ball p₀ r_g := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 := norm_pt3_sub_le (proj2 z) x₀ (-L / 2) (-L / 2)
          rw [sub_self, abs_zero, add_zero] at h1
          have htri : ‖q + τ • b3 2 - p₀‖ ≤ ‖q - p₀‖ + ‖τ • b3 2‖ := by
            simpa [add_sub_right_comm] using norm_add_le (q - p₀) (τ • b3 2)
          have hτb : ‖τ • b3 2‖ = |τ| := by
            rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
          rw [hτb] at htri
          have hτabs : |τ| < R0 := abs_lt.mpr hτ
          have hδ_half : δ ≤ r_g / 2 := min_le_left _ _
          dsimp only [R0] at hτabs; linarith
        exact AnalyticAt.comp (g := D) (f := fun t : ℝ => q + t • b3 2)
          (hD_an _ (hball_sub hmem)) (hline_an τ)
      have hg_all0 : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n => by
        have h1 := iteratedDeriv_comp_line 2 n (hA₁_sm i j) q 0
        have h2 := iteratedDeriv_comp_line 2 n (hA₂_sm i j) q 0
        simp only [zero_smul, add_zero] at h1 h2
        have hline_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hpx_mem : proj2 z ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hproj_lt
        have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (q + τ • b3 2) i j) :=
          (hA₁_sm i j).comp hline_cd
        have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (q + τ • b3 2) i j) :=
          (hA₂_sm i j).comp hline_cd
        change iteratedDeriv n (fun τ => A₁ (q + τ • b3 2) i j - A₂ (q + τ • b3 2) i j) 0 = 0
        rw [iteratedDeriv_fun_sub (hc1.contDiffAt.of_le (by simp))
            (hc2.contDiffAt.of_le (by simp)),
          h1, h2, hjet n (proj2 z) hpx_mem i j, sub_self]
      have hg_ev0 : g =ᶠ[𝓝 (0 : ℝ)] 0 :=
        analytic_eq_zero_of_all_iteratedDeriv_zero (hg_an 0 ⟨by linarith, hR0⟩) hg_all0
      have hg_zero_on := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
        ⟨by linarith, hR0⟩ hg_ev0
      have hz_eq : q + (z 2 + L / 2) • b3 2 = z := by
        ext k
        fin_cases k <;> simp [q, pt3_apply_0, pt3_apply_1, pt3_apply_2, proj2_apply_0,
          proj2_apply_1, b3, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hres := hg_zero_on (abs_lt.mp hτ_lt)
      dsimp only [g] at hres; rwa [hz_eq] at hres
    intro x hx
    exact sub_eq_zero.mp
      (hD_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hp0_mem hD_ev hx)
  intro x hx; ext i j; exact hentry i j x hx

/-- **Non-Vacuous `H¹(Q_L)` Real-Analytic 3D Anisotropic Calderón Up to Boundary-Fixing
Diffeomorphism:** directly upgrades `real_analytic_anisotropic_calderon_up_to_diffeo_3D` (PR #935)
using our proved `H¹(Q_L)` Tartar gauge invariance (`hasEqualWeakH1AnisoDtN_pushforward`). -/
theorem real_analytic_anisotropic_calderon_up_to_diffeo_3D_H1
    {L c_min C_max r_g : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3} {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hΦ₁_c2 : ContDiff ℝ 2 Φ₁) (hΨ₁_c2 : ContDiff ℝ 2 Ψ₁)
    (hΦ₂_c2 : ContDiff ℝ 2 Φ₂) (hΨ₂_c2 : ContDiff ℝ 2 Ψ₂)
    (himg₁ : Φ₁ '' boxSetND b3 L = boxSetND b3 L) (hinj₁ : Set.InjOn Φ₁ (boxSetND b3 L))
    (hleft₁ : ∀ x ∈ boxSetND b3 L, Ψ₁ (Φ₁ x) = x)
    (hright₁ : ∀ x ∈ boxSetND b3 L, Φ₁ (Ψ₁ x) = x)
    (hdet₁ : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ₁ x).det ≠ 0)
    (hΦ₁_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ₁ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ₁ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ₁_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ₁ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ₁ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (himg₂ : Φ₂ '' boxSetND b3 L = boxSetND b3 L) (hinj₂ : Set.InjOn Φ₂ (boxSetND b3 L))
    (hleft₂ : ∀ x ∈ boxSetND b3 L, Ψ₂ (Φ₂ x) = x)
    (hright₂ : ∀ x ∈ boxSetND b3 L, Φ₂ (Ψ₂ x) = x)
    (hdet₂ : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ₂ x).det ≠ 0)
    (hΦ₂_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ₂ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ₂ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hΨ₂_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ₂ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ₂ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hAtilde₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x i j))
    (hAtilde₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x i j))
    (hAtilde₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun x => pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x i j) U)
    (hAtilde₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun x => pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x i j) U)
    (hEtilde₁ : IsAnisoElliptic c_min C_max
      (pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁))
    (hEtilde₂ : IsAnisoElliptic c_min C_max
      (pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂))
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g)
      (pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁))
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g)
      (pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂) :
    ∀ x ∈ U,
      pushforwardAniso Ψ₁ (fun z => clmToMat (fderiv ℝ Φ₁ z)) A₁ x =
      pushforwardAniso Ψ₂ (fun z => clmToMat (fderiv ℝ Φ₂ z)) A₂ x := by
  have hdtn₁ := hasEqualWeakH1AnisoDtN_pushforward hL hc_min hA₁_cont hE₁ hΦ₁_c2 hΨ₁_c2
    himg₁ hinj₁ hleft₁ hright₁ hdet₁ hΦ₁_bdry hΨ₁_bdry rfl
    (fun i j => (hAtilde₁_sm i j).continuous) hEtilde₁
  have hdtn₂ := hasEqualWeakH1AnisoDtN_pushforward hL hc_min hA₂_cont hE₂ hΦ₂_c2 hΨ₂_c2
    himg₂ hinj₂ hleft₂ hright₂ hdet₂ hΦ₂_bdry hΨ₂_bdry rfl
    (fun i j => (hAtilde₂_sm i j).continuous) hEtilde₂
  have hdtn_tilde := hasEqualWeakH1AnisoDtN_trans hL hc_min
    (hasEqualWeakH1AnisoDtN_trans hL hc_min hdtn₁ hdtn)
    (hasEqualWeakH1AnisoDtN_symm hL hc_min hdtn₂)
  exact real_analytic_anisotropic_calderon_bdryNormal_3D_H1 hL hc_min hr_g hU_conn hx0 hx1 hball_sub
    hAtilde₁_sm hAtilde₂_sm hAtilde₁_an hAtilde₂_an hEtilde₁ hEtilde₂ hBNG₁ hBNG₂ hdtn_tilde

/-- **Non-Vacuous `H¹(Q_L)` Kohn–Vogelius Piecewise Real-Analytic + Jump Recovery:** -/
theorem kohn_vogelius_piecewise_analytic_aniso_3D_H1 {L c_min C_max C₀ r_g : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hC_max : 0 ≤ C_max) (hC₀ : 0 ≤ C₀) (hr_g : 0 < r_g)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁_bg A₂_bg : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁_bg x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂_bg x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁_bg x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂_bg x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁_bg) (hE₂ : IsAnisoElliptic c_min C_max A₂_bg)
    (hA₁_b : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |A₁_bg x i j| ≤ C₀)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁_bg)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂_bg)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁_sm i j).continuous)
      (fun i j => (hA₂_sm i j).continuous) hE₁ hE₂)
    {c₁ c₂ : ℝ} {D₁ D₂ : Set R3} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₁sub : D₁ ⊆ boxSetND b3 L) (hD₂sub : D₂ ⊆ boxSetND b3 L)
    (heq_jump : anisoWeakBilin L (anisoJumpCond A₁_bg c₁ D₁) (fun x => x 0) (fun x => x 0) =
      anisoWeakBilin L (anisoJumpCond A₁_bg c₂ D₂) (fun x => x 0) (fun x => x 0)) :
    (∀ x ∈ U, A₁_bg x = A₂_bg x) ∧
    (D₁ = D₂ → 0 < (volume D₁).toReal → c₁ = c₂) ∧
    (c₁ = c₂ → c₁ ≠ 0 → D₂ ⊆ D₁ → volume (D₁ \ D₂) = 0) ∧
    (∀ {d₀ ε₀ M : ℝ}, 0 < d₀ → 0 < ε₀ → 0 ≤ M → ∀ {x_star ν : R3}, ‖ν‖ = 1 →
      (∀ x ∈ D₂, d₀ ≤ ‖x - x_star‖) →
      (∀ ε, 0 < ε → ε < ε₀ → Metric.closedBall (x_star - (2 * ε) • ν) ε ⊆ D₁) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₁ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => ∑ j : Fin 3,
        (fderiv ℝ (greenHarmonic3D (x_star + ε • ν)) x (b3 j)) ^ 2) D₂ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
        (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
        ((A₁_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₁ volume) →
      (∀ ε, 0 < ε → ε < ε₀ → IntegrableOn (fun x => dotProduct
        (gradVec (greenHarmonic3D (x_star + ε • ν)) x)
        ((A₁_bg x).mulVec (gradVec (greenHarmonic3D (x_star + ε • ν)) x))) D₂ volume) →
      (∀ ε, 0 < ε → ε < ε₀ →
        |anisoWeakEnergy D₁ A₁_bg (greenHarmonic3D (x_star + ε • ν))
            (greenHarmonic3D (x_star + ε • ν)) -
          anisoWeakEnergy D₂ A₁_bg (greenHarmonic3D (x_star + ε • ν))
            (greenHarmonic3D (x_star + ε • ν))| ≤ M) →
      False) := by
  have hbg := real_analytic_anisotropic_calderon_bdryNormal_3D_H1 hL hc_min hr_g hU_conn hx0 hx1
    hball_sub hA₁_sm hA₂_sm hA₁_an hA₂_an hE₁ hE₂ hBNG₁ hBNG₂ hdtn
  have hA₁_m : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A₁_bg x i j)
      (volume.restrict (boxSetND b3 L)) := fun i j => (hA₁_sm i j).continuous.aestronglyMeasurable
  have hj := aniso_jump_amplitude_and_nested_uniqueness_3D hL hc_min hC₀ hE₁ hA₁_m hA₁_b
    hD₁ hD₂ hD₁sub hD₂sub heq_jump
  refine ⟨hbg, hj.1, hj.2, ?_⟩
  intro d₀ ε₀ M hd₀ hε₀ hM x_star ν hν hsep hball hg1 hg2 hA1 hA2 hbd
  exact aniso_isakov_exposed_inclusion_uniqueness_3D hL hc_min hC_max hd₀ hε₀ hM hE₁ hν
    hD₁ hD₂ hD₂sub hsep hball hg1 hg2 hA1 hA2 hbd

/-! ## Section 3: Non-Vacuous Anisotropic Calderón Capstone (AH52) -/

/-- **AH52 Capstone:** Bundles non-vacuous `H¹(Q_L)` weak conormal DtN recovery for:
1. Explicit corner-trace solvability (`cornerSqTrace L` admits a unique weak `H¹(Q_L)` lift),
2. Rough `C^{0,α}` 3D anisotropic boundary value determination
   (`rough_holder_aniso_bdry_determination_3D_H1`),
3. Real-analytic 3D anisotropic global uniqueness
   (`real_analytic_anisotropic_calderon_bdryNormal_3D_H1`). -/
theorem nonvacuous_anisotropic_calderon_3D_capstone :
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (_hc_min : 0 < c_min) {A : AnisoMatR 3}
      (_hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
      (_hE : IsAnisoElliptic c_min C_max A),
      ∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
          H10Box3 L hL ∧
        ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) ∧
    (∀ {L α c_min C_max L_A : ℝ}
      (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
      {A₁ A₂ : AnisoMatR 3}
      (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
      (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
      (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
      {x₀ : R2} (_hx0 : |x₀ 0| < L / 2) (_hx1 : |x₀ 1| < L / 2),
      (A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
        A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
          A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1) →
      (A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
        A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
          A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1) →
      (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
        |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) →
      (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
        |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) →
      HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ →
      A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2))) ∧
    (∀ {L c_min C_max r_g : ℝ}
      (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g)
      {U : Set R3} (_hU_conn : IsPreconnected U)
      {x₀ : R2} (_hx0 : |x₀ 0| < L / 2) (_hx1 : |x₀ 1| < L / 2),
      Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U →
      ∀ {A₁ A₂ : AnisoMatR 3}
      (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
      (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j)),
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U) →
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U) →
      ∀ (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂),
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁ →
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂ →
      HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁_sm i j).continuous)
        (fun i j => (hA₂_sm i j).continuous) hE₁ hE₂ →
      ∀ x ∈ U, A₁ x = A₂ x) :=
  ⟨fun {_ _ _} hL hc_min {_} hA_cont hE => corner_trace_dirichlet_solvable hL hc_min hA_cont hE,
   fun {_ _ _ _ _} hL hα0 hα1 hc_min hLA {_ _} hA₁_cont hA₂_cont hE₁ hE₂ {_} hx0 hx1
     hBNG₁ hBNG₂ h1 h2 hdtn =>
     rough_holder_aniso_bdry_determination_3D_H1 hL hα0 hα1 hc_min hLA hA₁_cont hA₂_cont hE₁ hE₂
       hx0 hx1 hBNG₁ hBNG₂ h1 h2 hdtn,
   fun {_ _ _ _} hL hc_min hr_g {_} hU {_} hx0 hx1 hsub {_ _} hA₁ hA₂ hAn₁ hAn₂ hE₁ hE₂
     hB1 hB2 hdtn =>
     real_analytic_anisotropic_calderon_bdryNormal_3D_H1 hL hc_min hr_g hU hx0 hx1 hsub
       hA₁ hA₂ hAn₁ hAn₂ hE₁ hE₂ hB1 hB2 hdtn⟩

end MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
