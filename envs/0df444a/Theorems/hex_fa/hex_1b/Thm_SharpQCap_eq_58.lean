-- Prove2me | Theorems.hex_fa.hex_1b.Thm_SharpQCap_eq_58
-- name    : SharpQCap.eq_58
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:22.336334+00:00
-- url     : https://prove2.me/theorems/fa1b0ab4-c888-571d-8885-db2d3ef48850
-- title:
--   Eq. (58) — $Q^{(1)}(\Omega[1/2])=Q(\Omega[1/2])=\log(d-1)$
-- statement:
--   For every $d\ge3$, $Q^{(1)}(\Omega[1/2])=\max_\rho I_c(\rho,\Omega[1/2])=\log_2(d-1)$ and $Q(\Omega[1/2])=\log_2(d-1)$.
--
--   Differences from the source:
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (58) (Q(Ω[1/2]) = log(d − 1)), p. 9

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_59.hex_7f.Def_SharpQCap_CoherentInfo
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (58), p. 9:
"If `p̃ := (p₀ + q, p₂, …, p_{d−1})/(1 − q)`, then `I_c(ρ, Ω[1/2]) = H(B) − H(E) = (1 − q)H(p̃) ≤
(1 − q) log(d − 1) ≤ log(d − 1)` (58). Equality is attained for `p₁ = 0` and the maximally mixed
state on `H_1̄`. Hence, and since `Ω[1/2]` is degradable, `Q(Ω[1/2]) = Q^(1)(Ω[1/2]) = log(d − 1)`."
-/

namespace SharpQCap

/-- **Eq. (58)**: `Q^(1)(Ω[1/2]) = Q(Ω[1/2]) = log(d − 1)` for `d ≥ 3`. -/
theorem eq_58 (d : ℕ) (hd : 3 ≤ d) :
    Q1 (omega d (1 / 2) (by norm_num) (by norm_num)) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) ∧
      Qcap (omega d (1 / 2) (by norm_num) (by norm_num)) =
        ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) := by sorry

end SharpQCap
