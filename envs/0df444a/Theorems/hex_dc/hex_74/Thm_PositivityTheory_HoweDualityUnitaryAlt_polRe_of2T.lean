-- Prove2me | Theorems.hex_dc.hex_74.Thm_PositivityTheory_HoweDualityUnitaryAlt_polRe_of2T
-- name    : PositivityTheory.HoweDualityUnitaryAlt.polRe_of2T
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:42.173555+00:00
-- url     : https://prove2.me/theorems/dc74e562-e4a4-5bc7-aa09-cc969c5a3b2f
-- title:
--   Howe Duality Unitary Alt: pol Re of2 T
-- statement:
--   The Howe Duality Unitary Alt construction uses the pol Re of2 T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/HoweMaximalTori/MaxFinTOfPublished.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/HoweMaximalTori/MaxFinTOfPublished.lean#L6-L6

import Mathlib
import Definitions.hex_85.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolReOf2T
import Definitions.hex_11.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxFinTOfPublished
import Theorems.hex_49.hex_03.Thm_GlobalTheory_CompanionTheory_ThetaK_polRe_of2T

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem PositivityTheory.HoweDualityUnitaryAlt.polRe_of2T : PositivityTheory.ThKR.JoinTri → PositivityTheory.HoweDualityUnitaryAlt.MaxFinT → PositivityTheory.ThKF.ArchOp → PositivityTheory.ThKF.ArchLie → PositivityTheory.ThKF.ArchUniq → PositivityTheory.ThKF.PolCount → PositivityTheory.ThKF.CartanConj → PositivityTheory.ThKF.CartanMove → GlobalTheory.ThK.KCoinv → PositivityTheory.ThKF.ILeft → GlobalTheory.ThK.PolRe := by sorry
