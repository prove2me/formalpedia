-- Prove2me | Theorems.hex_e8.hex_08.Thm_P2M_PositivityTheory_SiegelWeilFormula_KWhit_Ht_sigR_eq_cA__5c49c4c97482
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KWhit_Ht_sigR_eq_cA__5c49c4c97482
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:26.654951+00:00
-- url     : https://prove2.me/theorems/e808d041-2a25-537f-9f4e-ffc8e2cc241a
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KWhit Ht sig R eq c A  5c49c4c97482: P2 M Positivity Theory Siegel Weil Formula KWhit Ht sig R eq c A  5c49c4c97482
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KWhit Ht sig R eq c A  5c49c4c97482 construction uses the P2 M Positivity Theory Siegel Weil Formula KWhit Ht sig R eq c A  5c49c4c97482 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/Height.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/Height.lean#L99-L103

import Definitions.hex_d1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_InFrameForm
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Definitions.hex_cf.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_FinIndex
import Definitions.hex_c9.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_EvLatLatO
import Definitions.hex_a8.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetSqNormEqHermitianBlockFormulaStatement
import Definitions.hex_61.hex_22.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_Height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KWhit_Ht_sigR_eq_cA__5c49c4c97482 (z : AF F ⊗[F] E) : HeckeCharacterZeroLocus.SiegelWeilU.sigR (AF F) σ z = cA σ z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KWhit».«Ht».«sigR_eq_cA'» := P2M_PositivityTheory_SiegelWeilFormula_KWhit_Ht_sigR_eq_cA__5c49c4c97482
