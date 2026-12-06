-- Prove2me | Theorems.hex_f8.hex_60.Thm_GlobalTheory_RegSch_EmbLevel_compInf_sigR
-- name    : GlobalTheory.RegSch.EmbLevel.compInf_sigR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:48.057391+00:00
-- url     : https://prove2.me/theorems/f860d821-05a5-5657-958e-4651a71bf7d4
-- title:
--   Emb Level: comp Inf sig R
-- statement:
--   The Emb Level construction uses the comp Inf sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepLatticeHyperbolicEmbedding.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepLatticeHyperbolicEmbedding.lean#L61-L66

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecMapResolution
import Definitions.hex_90.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KeepLatticeHyperbolicEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.EmbLevel
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.RegSch.EmbLevel.compInf_sigR (σ : E →ₐ[F] E) (w : InfinitePlace F) (x : AF F ⊗[F] E) :
    compInf F E w (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ x) = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ (compInf F E w x) := by sorry
