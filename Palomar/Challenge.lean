/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Fréchet Derivative of the Nonlinear Weak `H¹(Q_L)` 3D Anisotropic DtN Map and Gauge-Free Boundary Cofactor Recovery

Seven self-contained Mathlib-only theorems in the non-vacuous Hilbert Sobolev space `H¹(Q_L)` on
the 3D cube `Q_L = (-L/2, L/2]³`:

1. `abs_dtnPairing_taylor_le_and_hasDerivAt`: exact quantitative `O(t²)` Taylor remainder bound and
   differentiability at `t = 0` of `t ↦ ⟨Λ_{A₀ + t H} G, K⟩` for any bounded measurable uniformly
   elliptic background `A₀` and bounded measurable symmetric perturbation `H`.
2. `nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1`: first-order agreement of the nonlinear
   weak `H¹` DtN maps `Λ_{I₃ + t H}` and `Λ_{I₃}` forces the solenoidal projection and Saint-Venant
   tensor of `𝓕(tr H · I - H)` to vanish and `𝓕 H ξ` to be an infinitesimal diffeomorphism gauge
   at every `ξ ≠ 0`.
3. `nonlinear_aniso_dtn_solenoidal_uniqueness_and_recon_3D_H1`: solenoidal `L²` uniqueness from
   first-order vanishing of the nonlinear weak `H¹` DtN map, plus exact closed-form Sharafutdinov
   reconstruction from `t`-derivatives of the nonlinear complexified pairing on 3 harmonic probes.
4. `exists_isBdryShear`: explicit global `C∞` diffeomorphism `(Φ, Ψ)` of `ℝ³` preserving `Q_L`,
   fixing all six faces pointwise, equal to the identity outside a ball, with `det(DΦ) > 0`,
   `DΦ(p₀) v = v + v₂ b`, and `‖Ψ x - p₀‖ ≤ (1 + ‖b‖) ‖x - p₀‖`.
5. `gauge_free_aniso_bdry_cofactor_recon_3D_H1`: gauge-free boundary reconstruction — for any
   continuous uniformly elliptic `A` that is `C^{0,α}` Hölder continuous at `p₀ = (x₀, -L/2)` in
   the open bottom face (with ZERO normalization of mixed entries or `det A_T`), explicit oscillating
   probe DtN energies converge to `roughTanMass * √(bdryCofactorQuad A p₀ ξ)`.
6. `gauge_free_aniso_bdry_cofactor_and_metric_determination_3D_H1`: gauge-free Lee–Uhlmann boundary
   determination — equal weak `H¹` DtN maps force equal boundary cofactors `A₂₂ A_T - A_{T2} A_{2T}`
   and equal tangential blocks of the boundary Riemannian metric `(det A) A⁻¹` at `p₀`.
7. `gauge_orbit_bdry_value_nonuniqueness_and_tilted_witness_3D_H1`: sharpness non-uniqueness
   (every continuous uniformly elliptic `A` has a boundary-fixing pushforward `B` with identical
   weak DtN map and boundary cofactor yet `B p₀ ≠ A p₀`, preserving `C∞`), plus the explicit
   `tiltedMat` witness violating both `A_{T2} = 0` and `det A_T = 1`.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AnisotropicFrechetGaugeBdry3DChallenge
open MeasureTheory Filter Topology Metric Set Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix FourierTransform

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

/-- Uniform symmetry and ellipticity `c_min |v|² ≤ vᵀ A(x) v ≤ C_max |v|²`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

noncomputable def gradProjCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 3 => EuclideanSpace.proj j.succ)

/-- `L²(Q_L; ℝ³)` norm of the weak gradient component of `U ∈ L²(Q_L; ℝ⁴)`. -/
noncomputable def h1GradNorm (L : ℝ) (U : H1Ambient L) : ℝ :=
  ‖gradProjCLM.compLpL 2 (μBox3 L) U‖

def IsMeasurableAnisoElliptic (L c_min C_max : ℝ) (A : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (μBox3 L)) ∧
  (∀ᵐ x ∂(μBox3 L), (A x).IsSymm ∧
    ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
      dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))

/-- Essentially bounded symmetric measurable matrix perturbation on `Q_L`. -/
def IsBddSymmPert (L M : ℝ) (H : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => H x i j) (μBox3 L)) ∧
  ∀ᵐ x ∂(μBox3 L), (H x).IsSymm ∧ ∀ i j : Fin 3, |H x i j| ≤ M

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- Weak conormal `H¹(Q_L)` DtN equality (`Λ_{A₁} = Λ_{A₂}`) on all `C²` boundary data. -/
def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

open Classical in
/-- Total weak `H¹(Q_L)` DtN pairing `⟨Λ_A G, H⟩`: equals `∫_{Q_L} (∇U)ᵀ A (∇H) dx` for the unique
weak `A`-harmonic Dirichlet lift `U ∈ G + H¹₀(Q_L)` whenever a unique lift exists, and `0` else. -/
noncomputable def weakDtNVal (L : ℝ) (A : AnisoMatR 3) (G H : H1Ambient L) : ℝ :=
  if h : ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L then
    h1AnisoBilin L A h.choose H
  else 0

open Classical in
/-- Canonical `H¹(Q_L)` jet representative of a `C¹` function `u : R3 → ℝ`. -/
noncomputable def embJet (L : ℝ) (u : R3 → ℝ) : H1Ambient L :=
  if h : ∃ G : H1Ambient L, IsH1Jet L u G then h.choose else 0

/-- Complexified (bilinear) weak `H¹(Q_L)` DtN pairing on complex boundary data `u, v : R3 → ℂ`. -/
noncomputable def weakDtNValC (L : ℝ) (A : AnisoMatR 3) (u v : R3 → ℂ) : ℂ :=
  let g₁ := embJet L (fun x => (u x).re)
  let g₂ := embJet L (fun x => (u x).im)
  let h₁ := embJet L (fun x => (v x).re)
  let h₂ := embJet L (fun x => (v x).im)
  ((weakDtNVal L A g₁ h₁ - weakDtNVal L A g₂ h₂ : ℝ) : ℂ) +
    Complex.I * ((weakDtNVal L A g₁ h₂ + weakDtNVal L A g₂ h₁ : ℝ) : ℂ)

/-- First-order vanishing at `t = 0` of `t ↦ ⟨Λ_{I₃ + t H} g, h⟩` on all real `C²` data. -/
def DtNFirstOrderVanishes (L : ℝ) (H : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    HasDerivAt (fun t : ℝ => weakDtNVal L (fun x => 1 + t • H x) (embJet L g) (embJet L h)) 0 0

/-- Complex-valued `m`-tensor field on `ℝᵈ`. -/
abbrev SymTensor (m d : ℕ) := Rd d → (Fin m → Fin d) → ℂ

/-- Real `3 × 3` matrix field viewed as a complex symmetric `2`-tensor field. -/
def matToTensor (H : AnisoMatR 3) : SymTensor 2 3 :=
  fun x idx => ((H x (idx 0) (idx 1) : ℝ) : ℂ)

def tensorMap {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (T : (Fin m → Fin d) → ℂ)
    (idx : Fin m → Fin d) : ℂ :=
  ∑ j : Fin m → Fin d, T j * ∏ k : Fin m, A (idx k) (j k)

def projPerpMat {d : ℕ} (ξ : Rd d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (if i = j then 1 else 0) - ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)

def solProjM (m : ℕ) {d : ℕ} (ξ : Rd d) (T : (Fin m → Fin d) → ℂ) : (Fin m → Fin d) → ℂ :=
  tensorMap (projPerpMat ξ) T

def crossMat3C (ξ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(ξ 2 : ℂ), (ξ 1 : ℂ);
     (ξ 2 : ℂ), 0, -(ξ 0 : ℂ);
     -(ξ 1 : ℂ), (ξ 0 : ℂ), 0]

def saintVenantM (m : ℕ) (ξ : R3) (T : (Fin m → Fin 3) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (crossMat3C ξ) T

def frameMat (b : OrthonormalBasis (Fin 3) ℝ R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a i => (b a i : ℂ)

def countOnes {m : ℕ} (idx : Fin m → Fin 3) : ℕ :=
  (Finset.univ.filter (fun k : Fin m => idx k = 1)).card

def lagrangeWeight (m : ℕ) (k r : Fin (m + 1)) : ℂ :=
  ((m.choose k.1 : ℂ)⁻¹) * ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
    (Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (fun j : Fin (m + 1) => (j : ℂ)) r).coeff
      k.1

def sharafutdinovReconFrame (m : ℕ) (vals : Fin (m + 1) → ℂ) (idx : Fin m → Fin 3) : ℂ :=
  if ∀ i : Fin m, idx i ≠ 2 then
    ∑ r : Fin (m + 1),
      lagrangeWeight m ⟨countOnes idx, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ r *
        vals r
  else 0

def sharafutdinovRecon3D (m : ℕ) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (vals : Fin (m + 1) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (frameMat b)ᴴ (sharafutdinovReconFrame m vals)

def tensorTrace3 (T : (Fin 2 → Fin 3) → ℂ) : ℂ :=
  ∑ k : Fin 3, T ![k, k]

def traceRev3 (T : (Fin 2 → Fin 3) → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (if idx 0 = idx 1 then tensorTrace3 T else 0) - T idx

def fourierAnisoGauge (ξ : R3) (w : Fin 3 → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (ξ (idx 0) : ℂ) * w (idx 1) + (ξ (idx 1) : ℂ) * w (idx 0) -
    if idx 0 = idx 1 then ∑ k : Fin 3, (ξ k : ℂ) * w k else 0

def cgoHarmWave1 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I *
    (((⟪Real.pi • ξ, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪(Real.pi * ‖ξ‖) • η, x⟫ : ℝ) : ℂ)))

def cgoHarmWave2 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I *
    (((⟪Real.pi • ξ, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪(-(Real.pi * ‖ξ‖)) • η, x⟫ : ℝ) : ℂ)))

def probeOrthDir (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) : R3 :=
  (1 / Real.sqrt (1 + (r : ℝ) ^ 2)) • (-(r : ℝ) • b 0 + b 1)

/-- Boundary cofactor matrix `M₂₂ M_T - M_{T2} M_{2T}` of a `3 × 3` matrix. -/
def bdryCofactorMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 2 2 * M 0 0 - M 0 2 ^ 2, M 2 2 * M 0 1 - M 0 2 * M 1 2;
     M 2 2 * M 0 1 - M 0 2 * M 1 2, M 2 2 * M 1 1 - M 1 2 ^ 2]

/-- Boundary cofactor matrix of a conductivity at `p`. -/
def bdryCofactor2 (A : AnisoMatR 3) (p : R3) : Matrix (Fin 2) (Fin 2) ℝ :=
  bdryCofactorMat (A p)

/-- Boundary cofactor quadratic form at `p`, evaluated at tangential frequency `ξ ∈ ℝ²`. -/
def bdryCofactorQuad (A : AnisoMatR 3) (p : R3) (ξ : R2) : ℝ :=
  bdryCofactor2 A p 0 0 * ξ 0 ^ 2 + 2 * bdryCofactor2 A p 0 1 * (ξ 0 * ξ 1) +
    bdryCofactor2 A p 1 1 * ξ 1 ^ 2

/-- Associated 3D Riemannian metric `g = (det A) A⁻¹` of a 3D anisotropic conductivity `A`. -/
noncomputable def metricOfCond3D (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.det • A⁻¹

/-- Hölder continuity of exponent `α` at `p` along the cube `Q_L`. -/
def IsHolderAtOnBox (L : ℝ) (p : R3) (α : ℝ) (f : R3 → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ boxSetND b3 L, |f x - f p| ≤ C * ‖x - p‖ ^ α

/-- Explicit `C²` 1D polynomial mollifier supported on `[-1, 1]`. -/
noncomputable def polyMollifier1D (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0

/-- Explicit `C³` normal cutoff transition on `[0, 1]`. -/
noncomputable def smoothstep7 (v : ℝ) : ℝ :=
  if v ≤ 0 then 1
  else if v < 1 then 1 - 35 * v ^ 4 + 84 * v ^ 5 - 70 * v ^ 6 + 20 * v ^ 7
  else 0

noncomputable def roughTanBump (x₀ : R2) (s : ℝ) (x : R3) : ℝ :=
  polyMollifier1D ((x 0 - x₀ 0) / s) * polyMollifier1D ((x 1 - x₀ 1) / s)

noncomputable def roughNormCut (L r₀ : ℝ) (x : R3) : ℝ :=
  smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)

noncomputable def roughWkbCosBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x *
    Real.cos ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)

noncomputable def roughWkbSinBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x *
    Real.sin ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)

/-- Tangential `L²` norm squared `(350 / 429)²` of `roughTanBump x₀ 1`. -/
noncomputable def roughTanMass : ℝ := (350 / 429 : ℝ) ^ 2

/-- Weak `H¹(Q_L)` DtN energy of `A` on the explicit oscillating boundary probe pair at `(x₀, -L/2)`. -/
noncomputable def bdryProbeEnergy (L : ℝ) (A : AnisoMatR 3) (x₀ ξ : R2) (s : ℝ) : ℝ :=
  weakDtNVal L A (embJet L (roughWkbCosBdry L (L / 2) x₀ ξ s))
      (embJet L (roughWkbCosBdry L (L / 2) x₀ ξ s)) +
    weakDtNVal L A (embJet L (roughWkbSinBdry L (L / 2) x₀ ξ s))
      (embJet L (roughWkbSinBdry L (L / 2) x₀ ξ s))

/-- Smooth diffeomorphism `(Φ, Ψ)` of `ℝ³` preserving `Q_L`, fixing all six faces pointwise, equal
to the identity off a ball, with `det(DΦ) > 0`, `DΦ(p) v = v + v₂ b`, and `‖Ψ x - p‖ ≤ (1 + ‖b‖) ‖x - p‖`. -/
def IsBdryShear (L : ℝ) (p b : R3) (Φ Ψ : R3 → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧
  ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
  (∀ x, Ψ (Φ x) = x) ∧
  (∀ x, Φ (Ψ x) = x) ∧
  (∀ x, Φ x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L) ∧
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
    Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y) ∧
  (∀ x, 0 < (fderiv ℝ Φ x).det) ∧
  Φ p = p ∧
  (∀ v : R3, fderiv ℝ Φ p v = v + v 2 • b) ∧
  (∃ R : ℝ, ∀ x, x ∉ Metric.closedBall p R → Φ x = x) ∧
  (∀ x, ‖Ψ x - p‖ ≤ (1 + ‖b‖) * ‖x - p‖)

/-- Concrete constant tilted anisotropic conductivity with `A₀₂ = A₁₂ = 1 ≠ 0` and `det A_T = 2 ≠ 1`. -/
def tiltedMat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 1; 1, 1, 3]


/-- **Exact Quadratic Taylor Bound & Differentiability of the Nonlinear Weak `H¹` DtN Map:**
for any measurable uniformly elliptic background `A₀` and bounded measurable symmetric `H`,
`t ↦ ⟨Λ_{A₀ + t H} G, K⟩` satisfies an explicit `O(t²)` remainder bound for `6 M |t| ≤ c_min`
and has derivative `∫_{Q_L} (∇U_h)ᵀ H (∇U_g) dx` at `t = 0`. -/
theorem abs_dtnPairing_taylor_le_and_hasDerivAt {L c_min C_max M : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {A₀ H : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A₀) (hM : 0 ≤ M)
    (hH : IsBddSymmPert L M H) {G K Ug Uh : H1Ambient L}
    (hG : G ∈ H1Box3 L) (hK : K ∈ H1Box3 L)
    (hUg_harm : IsWeakH1AnisoHarmonic L A₀ Ug) (hUg_sub : Ug - G ∈ H10Box3 L)
    (hUh_harm : IsWeakH1AnisoHarmonic L A₀ Uh) (hUh_sub : Uh - K ∈ H10Box3 L) :
    (∀ t : ℝ, 6 * M * |t| ≤ c_min →
      |weakDtNVal L (fun x => A₀ x + t • H x) G K - weakDtNVal L A₀ G K -
          t * h1AnisoBilin L H Uh Ug| ≤
        (9 * M ^ 2 * (c_min / 2)⁻¹ * ((C_max + c_min / 2) / (c_min / 2))) * t ^ 2 *
          h1GradNorm L G * h1GradNorm L K) ∧
    HasDerivAt (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G K)
      (h1AnisoBilin L H Uh Ug) 0 := by
  sorry

/-- **Nonlinear-to-Gauge Theorem at `A₀ = I₃`:**
if the nonlinear weak `H¹` DtN maps of `I₃ + t H` and `I₃` agree to first order at `t = 0` for a
bounded measurable symmetric `H` supported in `Q_L`, then at every `ξ ≠ 0` both `solProjM` and
`saintVenantM` of `𝓕(tr H · I - H)` vanish and `𝓕 H ξ` is an infinitesimal diffeomorphism gauge. -/
theorem nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) (hfirst : DtNFirstOrderVanishes L H)
    {ξ : R3} (hξ : ξ ≠ 0) :
    solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
      saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
      ∃ w : Fin 3 → ℂ,
        (fun idx => 𝓕 (fun x => matToTensor H x idx) ξ) = fourierAnisoGauge ξ w := by
  sorry

/-- **Solenoidal Uniqueness and Closed-Form Reconstruction from the Nonlinear Weak `H¹` DtN Map:**
(1) if `tr H · I - H` is solenoidal and `DtNFirstOrderVanishes L H`, then `H =ᵐ[volume] 0`;
(2) for any bounded measurable symmetric `H` supported in `Q_L` and `ξ ≠ 0`, three `t`-derivatives
of the nonlinear complexified weak DtN pairing on explicit harmonic CGO probes reconstruct
`solProjM 2 ξ (𝓕(tr H · I - H) ξ)` in closed form. -/
theorem nonlinear_aniso_dtn_solenoidal_uniqueness_and_recon_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) :
    (DtNFirstOrderVanishes L H →
      (∀ ξ : R3, ξ ≠ 0 →
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) =
          fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) →
      H =ᵐ[volume] 0) ∧
    (∀ {ξ : R3}, ξ ≠ 0 → ∀ (b : OrthonormalBasis (Fin 3) ℝ R3),
      b 2 = (‖ξ‖⁻¹ : ℝ) • ξ →
      sharafutdinovRecon3D 2 b (fun r : Fin 3 =>
          (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
            deriv (fun t : ℝ => weakDtNValC L (fun x => 1 + t • H x)
              (cgoHarmWave2 ξ (probeOrthDir b r))
              (cgoHarmWave1 ξ (probeOrthDir b r))) 0) =
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ)) := by
  sorry

/-- **Existence of an Explicit Boundary-Fixing Smooth Cube Shear:**
for every interior point `p₀ = (x₀, -L/2)` of the bottom face and every tangential vector `b`
(`b 2 = 0`), there exists a global `C∞` diffeomorphism `(Φ, Ψ)` of `ℝ³` preserving `Q_L`, fixing
all six faces pointwise, equal to the identity off a ball, with `det(DΦ) > 0` and
`DΦ(p₀) v = v + v₂ b`. -/
theorem exists_isBdryShear {L : ℝ} (hL : 0 < L) {x₀ : R2} (hx0 : |x₀ 0| < L / 2)
    (hx1 : |x₀ 1| < L / 2) {b : R3} (hb : b 2 = 0) :
    ∃ Φ Ψ : R3 → R3, IsBdryShear L (pt3 x₀ (-L / 2)) b Φ Ψ := by
  sorry

/-- **Gauge-Free Boundary Cofactor Reconstruction in `H¹(Q_L)`:**
for any continuous uniformly elliptic conductivity `A` that is `C^{0,α}` Hölder continuous at
`p₀ = (x₀, -L/2)` (with ZERO normalization of mixed entries or `det A_T`), the weak `H¹` DtN
energies of explicit oscillating boundary probes converge to
`roughTanMass * √(bdryCofactorQuad A p₀ ξ)` as `s → 0⁺`. -/
theorem gauge_free_aniso_bdry_cofactor_recon_3D_H1 {L c C α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A x i j))
    {ξ : R2} (hξ : ξ ≠ 0) :
    Tendsto (bdryProbeEnergy L A x₀ ξ) (𝓝[>] 0)
      (𝓝 (roughTanMass * Real.sqrt (bdryCofactorQuad A (pt3 x₀ (-L / 2)) ξ))) := by
  sorry

/-- **Gauge-Free Lee–Uhlmann Boundary Cofactor & Boundary Metric Determination in `H¹(Q_L)`:**
two continuous uniformly elliptic conductivities `A₁, A₂`, Hölder continuous at `p₀ = (x₀, -L/2)`
and with equal weak `H¹(Q_L)` DtN maps, have equal boundary cofactors `A₂₂ A_T - A_{T2} A_{2T}`
and equal tangential blocks of the 3D Riemannian metric `(det A) A⁻¹` at `p₀`. -/
theorem gauge_free_aniso_bdry_cofactor_and_metric_determination_3D_H1 {L c C α : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol₁ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₁ x i j))
    (hhol₂ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₂ x i j))
    (hDtN : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    bdryCofactor2 A₁ (pt3 x₀ (-L / 2)) = bdryCofactor2 A₂ (pt3 x₀ (-L / 2)) ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 0 0 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 0 0 ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 0 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 0 1 ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 1 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 1 1 := by
  sorry

/-- **Sharpness Non-Uniqueness of Full Boundary Values & Concrete Unnormalized Tilted Witness:**
(1) every continuous uniformly elliptic `A` admits a companion `B` (smooth whenever `A` is smooth)
with identical weak `H¹` DtN map and identical boundary cofactor at `p₀` yet `B p₀ ≠ A p₀`;
(2) `tiltedMat = !![2, 0, 1; 0, 1, 1; 1, 1, 3]` satisfies all hypotheses of the gauge-free boundary
theorems while violating both `A_{T2} = 0` and `det A_T = 1`, with boundary cofactor `!![5, -1; -1, 2]`. -/
theorem gauge_orbit_bdry_value_nonuniqueness_and_tilted_witness_3D_H1 :
    (∀ {L c C : ℝ} (hL : 0 < L), 0 < c → ∀ {A : AnisoMatR 3},
      (∀ i j : Fin 3, Continuous (fun x => A x i j)) → IsAnisoElliptic c C A →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      ∃ (c' C' : ℝ) (_ : 0 < c') (B : AnisoMatR 3),
        (∀ i j : Fin 3, Continuous (fun x => B x i j)) ∧
        IsAnisoElliptic c' C' B ∧ IsAnisoElliptic c' C' A ∧
        HasEqualWeakH1AnisoDtN L B A ∧
        B (pt3 x₀ (-L / 2)) ≠ A (pt3 x₀ (-L / 2)) ∧
        bdryCofactor2 B (pt3 x₀ (-L / 2)) = bdryCofactor2 A (pt3 x₀ (-L / 2)) ∧
        ((∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) →
          ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))) ∧
    (IsAnisoElliptic (1 / 4) 6 (fun _ : R3 => tiltedMat) ∧
      (∀ i j : Fin 3, Continuous (fun _ : R3 => tiltedMat i j)) ∧
      (∀ (L α : ℝ) (p : R3) (i j : Fin 3), IsHolderAtOnBox L p α (fun _ => tiltedMat i j)) ∧
      tiltedMat 0 2 ≠ 0 ∧ tiltedMat 1 2 ≠ 0 ∧
      tiltedMat 0 0 * tiltedMat 1 1 - tiltedMat 0 1 ^ 2 ≠ 1 ∧
      bdryCofactorMat tiltedMat = !![5, -1; -1, 2]) := by
  sorry

end AnisotropicFrechetGaugeBdry3DChallenge
end
