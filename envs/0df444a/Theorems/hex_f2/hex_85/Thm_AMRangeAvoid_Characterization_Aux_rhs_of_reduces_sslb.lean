-- Prove2me | Theorems.hex_f2.hex_85.Thm_AMRangeAvoid_Characterization_Aux_rhs_of_reduces_sslb
-- name    : AMRangeAvoid.Characterization.Aux.rhs_of_reduces_sslb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:32.575964+00:00
-- url     : https://prove2.me/theorems/f2855567-4a8c-533a-83b3-aa28fc46b764
-- title:
--   Reductions to SSLB yield a verifier whose targeted hitting strings reduce to Avoid
-- statement:
--   This is the direction (i) $\Rightarrow$ (ii) of Corollary 3.8, isolated from the two theorems it uses.
--
--   Let $\Pi$ be a promise problem with a deterministic polynomial-time many-one reduction $f$ to Structured Set Lower Bound, so that $f(\Pi_{\mathrm{YES}})\subseteq\mathrm{SSLB}_{\mathrm{YES}}$ and $f(\Pi_{\mathrm{NO}})\subseteq\mathrm{SSLB}_{\mathrm{NO}}$. Assume that the concrete shifted-hash verifier $V_{\mathrm{SSLB}}$ of Theorem 3.3 witnesses $\mathrm{SSLB}\in\mathrm{prAM}_{1,1/3}$, and that the $V_{\mathrm{SSLB}}$-Targeted Hitting String problem reduces to Avoid (Theorem 3.5). Then there is an Arthur–Merlin verifier $V$ such that
--
--   $$V \text{ witnesses } \Pi\in\mathrm{prAM}_{1,1/3}\quad\text{and}\quad V\text{-THS}\le_p \mathrm{Avoid}.$$
--
--   The verifier $V$ runs $V_{\mathrm{SSLB}}$ on $f(x)$; since the challenge and response lengths of an AM verifier must depend only on $|x|$, $V$ pads both messages to a polynomial bound on $|f(x)|$ and ignores the extra bits. Targeted hitting strings for $V$ are obtained from those of $V_{\mathrm{SSLB}}$ on $f(x)$ by padding.
--
--   **Formalization Note** All machines are Mathlib `TM2` machines with polynomial clocks; the theorems 3.3 and 3.5 enter as hypotheses.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, proof of Corollary 3.8, (i) ⇒ (ii), printed p.18 (PDF p.20), combining Theorems 3.3 and 3.5

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem rhs_of_reduces_sslb (problem : PromiseProblem)
    (hred : PromiseReduces problem SSLB)
    (hV : WitnessesAM SSLB sslbVerifier)
    (hS : SearchReducesToAvoid (TargetedHitting SSLB sslbVerifier)) :
    ∃ V : AMVerifier, WitnessesAM problem V ∧
      SearchReducesToAvoid (TargetedHitting problem V) := by sorry

end AMRangeAvoid.Characterization.Aux
