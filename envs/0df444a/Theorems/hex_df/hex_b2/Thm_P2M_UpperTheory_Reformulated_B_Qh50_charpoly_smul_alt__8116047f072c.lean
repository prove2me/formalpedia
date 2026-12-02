-- Prove2me | Theorems.hex_df.hex_b2.Thm_P2M_UpperTheory_Reformulated_B_Qh50_charpoly_smul_alt__8116047f072c
-- name    : P2M_UpperTheory_Reformulated_B_Qh50_charpoly_smul_alt__8116047f072c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:13.270578+00:00
-- url     : https://prove2.me/theorems/dfb22f72-d919-5db3-87d8-1a4f5e32997d
-- title:
--   P2 M Upper Theory Reformulated B Qh50 charpoly smul alt  8116047f072c: P2 M Upper Theory Reformulated B Qh50 charpoly smul alt  8116047f072c
-- statement:
--   The P2 M Upper Theory Reformulated B Qh50 charpoly smul alt  8116047f072c construction uses the P2 M Upper Theory Reformulated B Qh50 charpoly smul alt  8116047f072c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolySmul.lean#L3-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolySmul.lean#L3-L28

import Mathlib
import Definitions.hex_fd.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolySmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qh50_charpoly_smul_alt__8116047f072c.{u_1, u_2} :
    ∀ {k : Type u_1} {ι : Type u_2} [inst : Field k] [inst_1 : Fintype ι] [inst_2 : DecidableEq ι]
    (M : Matrix ι ι k) {c : k},
    c ≠ (0 : k) →
      (c • M).charpoly =
        (Polynomial.C : k → Polynomial k) (c ^ Fintype.card ι) *
          M.charpoly.comp ((Polynomial.C : k → Polynomial k) c⁻¹ * Polynomial.X) := by sorry

alias «UpperTheory».«Reformulated».«B».«Qh50».«charpoly_smul_alt».«» := P2M_UpperTheory_Reformulated_B_Qh50_charpoly_smul_alt__8116047f072c
