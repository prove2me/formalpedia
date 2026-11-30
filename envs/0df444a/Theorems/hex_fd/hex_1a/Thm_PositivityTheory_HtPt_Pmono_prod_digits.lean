-- Prove2me | Theorems.hex_fd.hex_1a.Thm_PositivityTheory_HtPt_Pmono_prod_digits
-- name    : PositivityTheory.HtPt.Pmono.prod_digits
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:28:33.301535+00:00
-- url     : https://prove2.me/theorems/fd1a32be-3eaa-4a16-83dc-1de08d7bec41
-- title:
--   Pmono: prod digits
-- statement:
--   The Pmono construction uses the prod digits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ProdDigits.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ProdDigits.lean#L58-L74

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_b7.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSplitIdempotentConjugation
import Definitions.hex_63.hex_73.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiRank
import Definitions.hex_10.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PmonoCount
import Definitions.hex_96.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdDigits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pmono

theorem PositivityTheory.HtPt.Pmono.prod_digits {p f : ℕ} (hp : p ≠ 0) (w : ℕ → NNReal) :
    (∏ d : Fin f → Fin p, if ∑ n : Fin f, (d n : ℕ) * p ^ (n : ℕ) = 0 then 1
      else w (∑ n : Fin f, (d n : ℕ) * p ^ (n : ℕ))) = ∏ m ∈ Finset.Icc 1 (p ^ f - 1), w m := by sorry
