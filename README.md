# Fréchet Derivative of the Nonlinear Weak H¹(Q_L) 3D Anisotropic DtN Map & Gauge-Free Lee–Uhlmann Boundary Cofactor Recovery (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of two nonlinear 3D anisotropic Calderón theorems on the cube `Q_L = (-L/2, L/2]³` in the non-vacuous Hilbert Sobolev space `H¹(Q_L)`:

1. **`abs_dtnPairing_taylor_le_and_hasDerivAt`** — Quantitative $O(t^2)$ Taylor remainder bound and Fréchet differentiability at $t = 0$ of $t \mapsto \langle \Lambda_{A_0 + t H} G, K \rangle$ for any bounded measurable uniformly elliptic background $A_0$ and bounded measurable symmetric perturbation $H$.
2. **`nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1`** — First-order agreement of the nonlinear weak $H^1$ DtN maps at $A_0 = I_3$ forces `solProjM` and `saintVenantM` of $\mathcal{F}(\mathrm{tr}\,H \cdot I - H)$ to vanish and $\mathcal{F}H(\xi)$ to be an infinitesimal diffeomorphism gauge at every $\xi \ne 0$.
3. **`nonlinear_aniso_dtn_solenoidal_uniqueness_and_recon_3D_H1`** — Solenoidal $L^2$ uniqueness from first-order vanishing of the nonlinear weak DtN map, plus closed-form Sharafutdinov reconstruction directly from $t$-derivatives of the nonlinear complexified pairing on three harmonic CGO probes.
4. **`exists_isBdryShear`** — Explicit global $C^\infty$ diffeomorphism $(\Phi, \Psi)$ of $\mathbb{R}^3$ preserving $Q_L$, fixing all six faces pointwise, equal to the identity off a ball, with $\det(D\Phi) > 0$, $D\Phi(p_0) v = v + v_2 b$, and $\|\Psi(x) - p_0\| \le (1 + \|b\|)\|x - p_0\|$.
5. **`gauge_free_aniso_bdry_cofactor_recon_3D_H1`** — Gauge-free $C^{0,\alpha}$ boundary cofactor reconstruction at $p_0 = (x_0, -L/2)$ without normalizing $A_{T2}$ or $\det A_T$: explicit oscillating probe weak $H^1$ DtN energies converge to `roughTanMass * √(bdryCofactorQuad A p₀ ξ)`.
6. **`gauge_free_aniso_bdry_cofactor_and_metric_determination_3D_H1`** — Gauge-free Lee–Uhlmann boundary determination: equal weak $H^1$ DtN maps imply equal boundary cofactors $A_{22} A_T - A_{T2} A_{2T}$ and equal tangential blocks of the boundary metric $(\det A) A^{-1}$ at $p_0$.
7. **`gauge_orbit_bdry_value_nonuniqueness_and_tilted_witness_3D_H1`** — Sharpness non-uniqueness of the full boundary value $A(p_0)$ (for every continuous uniformly elliptic $A$, a smooth boundary-fixing shear yields $B$ with equal weak DtN map and boundary cofactor yet $B(p_0) \ne A(p_0)$), plus the concrete unnormalized witness `tiltedMat = !![2, 0, 1; 0, 1, 1; 1, 1, 3]`.

## Scope & Attribution

- The boundary theorems recover a single point invariant on the open bottom face (no normal derivatives or interior recovery).
- The derivative theorems concern first-order directions at a fixed background (not nonlinear local uniqueness). Global 3D smooth anisotropic uniqueness up to diffeomorphism remains open and is not claimed.
- Boundary determination follows J. M. Lee and G. Uhlmann (1989), *Comm. Pure Appl. Math.* 42(8), 1097–1112 (`10.1002/cpa.3160420804`); tensor tomography follows V. A. Sharafutdinov (1994), *Integral Geometry of Tensor Fields* (`10.1515/9783110900095`).

## Verification

```bash
lake exe cache get
lake build AnisotropicFrechetGaugeBdry3D Palomar.Solution AxiomAudit
lake env lean AxiomAudit.lean
```

All seven comparator theorems depend solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
