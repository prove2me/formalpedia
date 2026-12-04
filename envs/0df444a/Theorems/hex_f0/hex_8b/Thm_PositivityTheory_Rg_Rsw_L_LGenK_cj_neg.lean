-- Prove2me | Theorems.hex_f0.hex_8b.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_neg
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.cj_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:20:00.055068+00:00
-- url     : https://prove2.me/theorems/f08b8ddd-d586-5d08-831c-91daca1f3e21
-- title:
--   LGen K: cj neg
-- statement:
--   The LGen K construction uses the cj neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKD.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKD.lean#L17-L18

import Definitions.hex_3c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKC
import Definitions.hex_ee.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.Rg.Rsw.L.LGenK.cj_neg {R : Type} [CommRing R] (s : R →+* R) {m p : Type} (M : Matrix m p R) : cj s (-M) = -cj s M := by sorry
