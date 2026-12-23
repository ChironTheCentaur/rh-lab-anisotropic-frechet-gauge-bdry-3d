/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import AnisotropicFrechetGaugeBdry3D

/-!
# Solution: Fréchet Derivative of the Nonlinear Weak `H¹(Q_L)` 3D Anisotropic DtN Map and Gauge-Free Boundary Cofactor Recovery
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


section Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma embJet_eq_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    embJet L u = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 := by
  have hex : ∃ G : H1Ambient L, IsH1Jet L u G := ⟨_, isH1Jet_embH1 hL hu⟩
  unfold embJet
  rw [dif_pos hex]
  exact eq_embH1_of_isH1Jet hL hu hex.choose_spec

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      exact ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨_, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => ?_⟩
    exact hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma weakDtNVal_eq_dtnPairing {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c C A)
    (G' H' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    weakDtNVal L A G'.1 H'.1 =
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing L A G' H' := by
  let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas
    hL hc hE G'
  let G0 : H1Ambient L := G'.1
  let u0 : H1Ambient L := u.1
  have hu_spec : IsWeakH1AnisoHarmonic L A u0 ∧ u0 - G0 ∈ H10Box3 L :=
    ⟨(isWeakHarmonic_iff hL A u0).mpr ⟨u.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic
          hL hc hE G'⟩,
      (mem_H10Box3_iff hL _).mpr ⟨(u - G').2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem
          hL hc hE G'⟩⟩
  have hex : ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G0 ∈ H10Box3 L := by
    refine ⟨u0, hu_spec, ?_⟩
    rintro V ⟨hV_harm, hV_sub⟩
    obtain ⟨hV_mem, hV_h⟩ := (isWeakHarmonic_iff hL A V).mp hV_harm
    obtain ⟨_, hV_0⟩ := (mem_H10Box3_iff hL _).mp hV_sub
    exact congrArg Subtype.val
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
        hL hc hE hV_0 hV_h)
  change weakDtNVal L A G0 H'.1 = _
  unfold weakDtNVal
  rw [dif_pos hex]
  have hch : hex.choose = u0 := (hex.choose_spec.2 u0 hu_spec).symm
  rw [hch]
  rw [MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing_eq hL hc hE G' H']
  rfl

private lemma weakDtNVal_eventuallyEq_dtnPairing {L c C M : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c C A₀) (hH : IsBddSymmPert L M H)
    (G' H' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G'.1 H'.1) =ᶠ[𝓝 0]
      (fun t : ℝ =>
        MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing L
          (fun x => A₀ x + t • H x) G' H') := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, 6 * M * |t| < c := by
    have hcont : Continuous fun t : ℝ => 6 * M * |t| := by fun_prop
    exact hcont.continuousAt.eventually_lt_const (by simpa using hc)
  filter_upwards [hev] with t ht
  exact weakDtNVal_eq_dtnPairing hL (by positivity : 0 < c / 2)
    (MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.isMeasurableAnisoElliptic_add_smul
      hE hH ht.le) G' H'

private lemma dtNFirstOrderVanishes_toExt {L M : ℝ} (hL : 0 < L) {H : AnisoMatR 3}
    (hH : IsBddSymmPert L M H) (hfirst : DtNFirstOrderVanishes L H) :
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.DtNFirstOrderVanishes
      L hL H := by
  intro g h hg hh
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hev := weakDtNVal_eventuallyEq_dtnPairing hL one_pos
    (MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.isMeasurableAnisoElliptic_one L)
    hH
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g hg1)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h hh1)
  refine hev.hasDerivAt_iff.mp ?_
  have h1 := hfirst g h hg hh
  rwa [embJet_eq_embH1 hL hg1, embJet_eq_embH1 hL hh1] at h1

private lemma hasEqualWeakH1AnisoDtN_toExt {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN
      hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  intro g h hg hh
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
    hL hc_min hA₁_cont hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
    hL hc_min hA₂_cont hE₂ G
  have hU₁ : IsWeakH1AnisoHarmonic L A₁ U₁.1 :=
    (isWeakHarmonic_iff hL A₁ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic
        hL hc_min hA₁_cont hE₁ G⟩
  have hU₂ : IsWeakH1AnisoHarmonic L A₂ U₂.1 :=
    (isWeakHarmonic_iff hL A₂ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic
        hL hc_min hA₂_cont hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem
        hL hc_min hA₁_cont hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem
        hL hc_min hA₂_cont hE₂ G⟩
  exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

private lemma hasEqualWeakH1AnisoDtN_ofExt {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN
      hL hc_min hA₁_cont hA₂_cont hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN L A₁ A₂ := by
  intro g h hg hh G H U₁ U₂ hG hH hU₁ hsub₁ hU₂ hsub₂
  have hGeq : G = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g
      (hg.of_le (by norm_num))).1 := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
  have hHeq : H = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h
      (hh.of_le (by norm_num))).1 := eq_embH1_of_isH1Jet hL (hh.of_le (by norm_num)) hH
  subst hGeq; subst hHeq
  obtain ⟨hU₁_mem, hU₁_harm⟩ := (isWeakHarmonic_iff hL A₁ U₁).mp hU₁
  obtain ⟨hU₂_mem, hU₂_harm⟩ := (isWeakHarmonic_iff hL A₂ U₂).mp hU₂
  obtain ⟨_, hsub₁_0⟩ := (mem_H10Box3_iff hL _).mp hsub₁
  obtain ⟨_, hsub₂_0⟩ := (mem_H10Box3_iff hL _).mp hsub₂
  have hu1 : (⟨U₁, hU₁_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
        hL hc_min hA₁_cont hE₁
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique
      hL hc_min hA₁_cont hE₁ hsub₁_0 hU₁_harm
  have hu2 : (⟨U₂, hU₂_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
        hL hc_min hA₂_cont hE₂
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique
      hL hc_min hA₂_cont hE₂ hsub₂_0 hU₂_harm
  have h1 : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
      hL hc_min hA₁_cont hE₁
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)))).1 :=
    congrArg Subtype.val hu1
  have h2 : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
      hL hc_min hA₂_cont hE₂
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)))).1 :=
    congrArg Subtype.val hu2
  rw [h1, h2]
  exact hdtn g h hg hh

private lemma roughWkbCosBdry_eq (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) :
    roughWkbCosBdry L r₀ x₀ ξ s =
      MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbCosBdry L r₀ x₀ ξ s := by
  funext x
  simp only [roughWkbCosBdry,
    MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbCosBdry,
    roughTanBump, MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughTanBump,
    roughNormCut, MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughNormCut,
    polyMollifier1D, MathlibExt.Analysis.Scattering.RoughCalderon3D.polyMollifier1D,
    smoothstep7, MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.smoothstep7]

private lemma roughWkbSinBdry_eq (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) :
    roughWkbSinBdry L r₀ x₀ ξ s =
      MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbSinBdry L r₀ x₀ ξ s := by
  funext x
  simp only [roughWkbSinBdry,
    MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbSinBdry,
    roughTanBump, MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughTanBump,
    roughNormCut, MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughNormCut,
    polyMollifier1D, MathlibExt.Analysis.Scattering.RoughCalderon3D.polyMollifier1D,
    smoothstep7, MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.smoothstep7]

private lemma bdryProbeEnergy_eq {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    (x₀ ξ : R2) (s : ℝ) :
    bdryProbeEnergy L A x₀ ξ s =
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.bdryProbeEnergy
        hL hc hA hE x₀ ξ s := by
  have hEm := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.isMeasurableAnisoElliptic_of_continuous (L := L) hA hE
  have hcos : ContDiff ℝ 1 (MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbCosBdry L (L / 2) x₀ ξ s) :=
    (MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.contDiff_roughWkbCosBdry L (L / 2) x₀ ξ s).of_le (by norm_num)
  have hsin : ContDiff ℝ 1 (MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.roughWkbSinBdry L (L / 2) x₀ ξ s) :=
    (MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D.contDiff_roughWkbSinBdry L (L / 2) x₀ ξ s).of_le (by norm_num)
  unfold bdryProbeEnergy
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.bdryProbeEnergy
  rw [roughWkbCosBdry_eq, roughWkbSinBdry_eq, embJet_eq_embH1 hL hcos, embJet_eq_embH1 hL hsin,
    weakDtNVal_eq_dtnPairing hL hc hEm, weakDtNVal_eq_dtnPairing hL hc hEm,
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing_eq hL hc hEm,
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing_eq hL hc hEm,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDtNPairingMeas_eq_continuous hL hc hA hE,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDtNPairingMeas_eq_continuous hL hc hA hE]

private lemma sharafutdinovRecon3D_eq_ext (m : ℕ) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (vals : Fin (m + 1) → ℂ) :
    sharafutdinovRecon3D m b vals =
      MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.sharafutdinovRecon3D m b vals := by
  funext idx
  unfold sharafutdinovRecon3D
    MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.sharafutdinovRecon3D
    tensorMap MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.tensorMap
    frameMat MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.frameMat
  refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
  unfold sharafutdinovReconFrame
    MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.sharafutdinovReconFrame
  by_cases h : ∀ i : Fin m, j i ≠ 2
  · rw [if_pos h, if_pos h]
    refine Finset.sum_congr rfl fun r _ => congrArg (· * vals r) ?_
    rfl
  · rw [if_neg h, if_neg h]

private lemma solProjM_eq_ext (m : ℕ) {d : ℕ} (ξ : Rd d) (T : (Fin m → Fin d) → ℂ) :
    solProjM m ξ T =
      MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.solProjM m ξ T := rfl

private lemma traceRev3_eq_ext (T : (Fin 2 → Fin 3) → ℂ) :
    traceRev3 T =
      MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.traceRev3 T := rfl

private lemma matToTensor_eq_ext (H : AnisoMatR 3) :
    matToTensor H =
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.matToTensor H := rfl

private lemma cgoHarmWave1_eq_ext (ξ η : R3) :
    cgoHarmWave1 ξ η =
      MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.cgoHarmWave1 ξ η := rfl

private lemma cgoHarmWave2_eq_ext (ξ η : R3) :
    cgoHarmWave2 ξ η =
      MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.cgoHarmWave2 ξ η := rfl

private lemma probeOrthDir_eq_ext (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) :
    probeOrthDir b r =
      MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.probeOrthDir b r := rfl

end Bridge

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
  let G' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨G, (mem_H1Box3_iff L G).mp hG⟩
  let K' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨K, (mem_H1Box3_iff L K).mp hK⟩
  have hUg_eq : Ug =
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas
        hL hc hE G').1 := by
    obtain ⟨hUg_mem, hUg_h⟩ := (isWeakHarmonic_iff hL A₀ Ug).mp hUg_harm
    obtain ⟨_, hUg_0⟩ := (mem_H10Box3_iff hL _).mp hUg_sub
    exact congrArg Subtype.val
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
        hL hc hE hUg_0 hUg_h)
  have hUh_eq : Uh =
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas
        hL hc hE K').1 := by
    obtain ⟨hUh_mem, hUh_h⟩ := (isWeakHarmonic_iff hL A₀ Uh).mp hUh_harm
    obtain ⟨_, hUh_0⟩ := (mem_H10Box3_iff hL _).mp hUh_sub
    exact congrArg Subtype.val
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
        hL hc hE hUh_0 hUh_h)
  subst hUg_eq; subst hUh_eq
  constructor
  · intro t ht
    have hEt :=
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.isMeasurableAnisoElliptic_add_smul
        hE hH ht
    have h1 := weakDtNVal_eq_dtnPairing hL (by positivity : 0 < c_min / 2) hEt G' K'
    have h2 := weakDtNVal_eq_dtnPairing hL hc hE G' K'
    rw [show weakDtNVal L (fun x => A₀ x + t • H x) G K = _ from h1,
      show weakDtNVal L A₀ G K = _ from h2]
    exact MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.abs_dtnPairing_taylor_le
      hL hc hE hM hH ht G' K'
  · exact (weakDtNVal_eventuallyEq_dtnPairing hL hc hE hH G' K').hasDerivAt_iff.mpr
      (MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.hasDerivAt_dtnPairing
        hL hc hE hM hH G' K')

theorem nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) (hfirst : DtNFirstOrderVanishes L H)
    {ξ : R3} (hξ : ξ ≠ 0) :
    solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
      saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
      ∃ w : Fin 3 → ℂ,
        (fun idx => 𝓕 (fun x => matToTensor H x idx) ξ) = fourierAnisoGauge ξ w :=
  MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1
    hL hM hH hsym hsupp (dtNFirstOrderVanishes_toExt hL hH hfirst) hξ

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
  refine ⟨fun hfirst hsol =>
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.nonlinear_aniso_dtn_solenoidal_uniqueness_3D_H1
        hL hM hH hsym hsupp (dtNFirstOrderVanishes_toExt hL hH hfirst) hsol,
    fun {ξ} hξ b hb2 => ?_⟩
  rw [sharafutdinovRecon3D_eq_ext, solProjM_eq_ext]
  simp_rw [traceRev3_eq_ext, matToTensor_eq_ext]
  rw [← MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.nonlinear_aniso_dtn_solenoidal_recon_3D_H1
    hL hM hH hsym hsupp hξ b hb2]
  refine congrArg
    (MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.sharafutdinovRecon3D 2 b)
    (funext fun r =>
      congrArg (fun z => (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ * z) ?_)
  simp_rw [probeOrthDir_eq_ext, cgoHarmWave1_eq_ext, cgoHarmWave2_eq_ext]
  let η := MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.probeOrthDir b r
  let u2 := MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.cgoHarmWave2 ξ η
  let u1 := MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.cgoHarmWave1 ξ η
  have hu2 : ContDiff ℝ 1 u2 :=
    MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.contDiff_cgoHarmWave _ 1
  have hu1 : ContDiff ℝ 1 u1 :=
    MathlibExt.Analysis.Scattering.LinearizedAnisotropicCalderonTensorTomography3D.contDiff_cgoHarmWave _ 1
  have h2r : ContDiff ℝ 1 (fun x => (u2 x).re) := Complex.reCLM.contDiff.comp hu2
  have h2i : ContDiff ℝ 1 (fun x => (u2 x).im) := Complex.imCLM.contDiff.comp hu2
  have h1r : ContDiff ℝ 1 (fun x => (u1 x).re) := Complex.reCLM.contDiff.comp hu1
  have h1i : ContDiff ℝ 1 (fun x => (u1 x).im) := Complex.imCLM.contDiff.comp hu1
  have hE1 := MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.isMeasurableAnisoElliptic_one L
  have e11 := weakDtNVal_eventuallyEq_dtnPairing hL one_pos hE1 hH
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h2r)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h1r)
  have e22 := weakDtNVal_eventuallyEq_dtnPairing hL one_pos hE1 hH
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h2i)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h1i)
  have e12 := weakDtNVal_eventuallyEq_dtnPairing hL one_pos hE1 hH
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h2r)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h1i)
  have e21 := weakDtNVal_eventuallyEq_dtnPairing hL one_pos hE1 hH
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h2i)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL _ h1r)
  have hev : (fun t : ℝ => weakDtNValC L (fun x => 1 + t • H x) u2 u1) =ᶠ[𝓝 0]
      (fun t : ℝ => MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairingC L
        (fun x => 1 + t • H x)
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL u2 hu2)
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C L hL u1 hu1)) := by
    filter_upwards [e11, e22, e12, e21] with t h11 h22 h12 h21
    unfold weakDtNValC
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairingC
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1C
    simp only [embJet_eq_embH1 hL h2r, embJet_eq_embH1 hL h2i,
      embJet_eq_embH1 hL h1r, embJet_eq_embH1 hL h1i, h11, h22, h12, h21]
  exact hev.deriv_eq

theorem exists_isBdryShear {L : ℝ} (hL : 0 < L) {x₀ : R2} (hx0 : |x₀ 0| < L / 2)
    (hx1 : |x₀ 1| < L / 2) {b : R3} (hb : b 2 = 0) :
    ∃ Φ Ψ : R3 → R3, IsBdryShear L (pt3 x₀ (-L / 2)) b Φ Ψ := by
  obtain ⟨Φ, Ψ, hS⟩ :=
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.exists_isBdryShear
      hL hx0 hx1 hb
  exact ⟨Φ, Ψ, hS.smooth, hS.smooth_inv, hS.left_inv, hS.right_inv, hS.mem_iff, hS.fix_bdry,
    hS.det_pos, hS.fix_pt, hS.deriv_pt, hS.eq_id_off, hS.dist_inv_le⟩

theorem gauge_free_aniso_bdry_cofactor_recon_3D_H1 {L c C α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A x i j))
    {ξ : R2} (hξ : ξ ≠ 0) :
    Tendsto (bdryProbeEnergy L A x₀ ξ) (𝓝[>] 0)
      (𝓝 (roughTanMass * Real.sqrt (bdryCofactorQuad A (pt3 x₀ (-L / 2)) ξ))) :=
  (MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_free_aniso_bdry_cofactor_recon_3D_H1
      hL hc hα0 hα1 hA hE hx0 hx1 hhol hξ).congr fun s => (bdryProbeEnergy_eq hL hc hA hE x₀ ξ s).symm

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
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 1 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 1 1 :=
  ⟨MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_free_aniso_bdry_cofactor_determination_3D_H1
      hL hc hα0 hα1 hA₁ hA₂ hE₁ hE₂ hx0 hx1 hhol₁ hhol₂
      (hasEqualWeakH1AnisoDtN_toExt hL hc hA₁ hA₂ hE₁ hE₂ hDtN),
   MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_free_aniso_bdry_metric_determination_3D_H1
      hL hc hα0 hα1 hA₁ hA₂ hE₁ hE₂ hx0 hx1 hhol₁ hhol₂
      (hasEqualWeakH1AnisoDtN_toExt hL hc hA₁ hA₂ hE₁ hE₂ hDtN)⟩

theorem gauge_orbit_bdry_value_nonuniqueness_and_tilted_witness_3D_H1 :
    (∀ {L c C : ℝ}, 0 < L → 0 < c → ∀ {A : AnisoMatR 3},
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
  refine ⟨fun {L c C} hL hc {A} hA hE {x₀} hx0 hx1 => ?_,
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.tiltedMat_witness⟩
  obtain ⟨c', C', hc', B, hB, hEB, hEA, hDtN, hne, hcof, hsm⟩ :=
    MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_orbit_bdry_value_nonuniqueness_3D_H1
      hL hc hA hE hx0 hx1
  exact ⟨c', C', hc', B, hB, hEB, hEA,
    hasEqualWeakH1AnisoDtN_ofExt hL hc' hB hA hEB hEA hDtN, hne, hcof, hsm⟩

end AnisotropicFrechetGaugeBdry3DChallenge
end
