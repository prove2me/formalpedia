-- Prove2me | Theorems.hex_dc.hex_4a.Thm_GaloisQudits_Review_claim_4
-- name    : GaloisQudits.Review.claim_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:48.722525+00:00
-- url     : https://prove2.me/theorems/dc4a4bd2-c75f-5a35-9c4e-3f43822fa20d
-- title:
--   Claim 4 — $\rho$ is determined by its trace values
-- statement:
--   Let $b=(b_i)_{i<s}$ be an $\mathbb F_2$-basis of $\mathbb F_q$. Then:
--
--   1. $\rho\mapsto(\operatorname{tr}(\alpha\rho))_{\alpha\in\mathbb F_q}$ is injective: the $q$ values $\operatorname{tr}(\alpha\rho)$ determine $\rho$;
--   2. $\rho\mapsto(\operatorname{tr}(b_i\rho))_{i<s}$ is a bijection $\mathbb F_q\to\mathbb F_2^s$: the $s$ values $\operatorname{tr}(b_i\rho)$ determine $\rho$;
--   3. $\operatorname{tr}(b_i\rho)$ is the $i$-th coordinate of $\rho$ in the dual basis $b^*$.
--
--   This is why $s$ qubit measurements recover one $\mathbb F_q$-valued syndrome component.
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
--   - reading: "knowing … is equivalent to knowing ρ itself" → injectivity of ρ ↦ (tr(αρ))_α; bijectivity of ρ ↦ (tr(b_iρ))_i onto F_2^s; reason: the converse direction (ρ determines the values) is a function; equivalence of knowledge is injectivity
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Claim 4, p. 18

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Claim 4 (arXiv:2605.18981v1, p. 18): `ρ ∈ F_q` is determined by the `q` values `tr(αρ)`, and by
the `s` values `tr(bᵢρ)` for any `F₂`-basis `(bᵢ)`; `ρ ↦ (tr(bᵢρ))ᵢ` is a bijection onto `F₂^s`, and
`tr(bᵢρ)` is the `i`-th coordinate of `ρ` in the dual basis. -/
theorem claim_4 {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {s : ℕ} (b : Module.Basis (Fin s) (ZMod 2) F) :
    Function.Injective (fun ρ : F => fun α : F => tr F (α * ρ)) ∧
    Function.Bijective (fun ρ : F => fun i : Fin s => tr F (b i * ρ)) ∧
    (∀ (ρ : F) (i : Fin s), tr F (b i * ρ) = DB (dualBasis b) ρ i) := by sorry

end GaloisQudits.Review
