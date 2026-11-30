-- Prove2me | Theorems.hex_df.hex_b5.Thm_Formalism_InvariantFactorPaths_KP_LL_pderiv_xi_rename_chainEmb_eq_zero
-- name    : Formalism.InvariantFactorPaths.KP.LL.pderiv_xi_rename_chainEmb_eq_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:36:52.615116+00:00
-- url     : https://prove2.me/theorems/dfb5c2df-16f3-46dc-97f2-9937cdfa0c7b
-- title:
--   LL: pderiv xi rename chain Emb eq zero
-- statement:
--   The LL construction uses the pderiv xi rename chain Emb eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/BihomogeneousPairs/LetterChainEmbeddings/PlusOp.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/BihomogeneousPairs/LetterChainEmbeddings/PlusOp.lean#L98-L104

import Definitions.hex_6d.hex_df.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_LatticeEqualHolds
import Definitions.hex_a6.hex_30.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_PlusOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.KP Formalism.InvariantFactorPaths.KP.LL
open Formalism.GM
open MvPolynomial Finset Formalism.GM.M Formalism.GM.M.PhiIntegrality
variable {p : ℕ} [Fact p.Prime]
variable {N r : ℕ} [NeZero r] {D : BlockData N}

theorem Formalism.InvariantFactorPaths.KP.LL.pderiv_xi_rename_chainEmb_eq_zero (y : MvPolynomial (Fin N × Fin r) ℚ_[p]) (c : Fin r) :
    pderiv (xiVar N r D.T.t c) (rename (chainEmb N r D.T.t) y) = 0 := by sorry
