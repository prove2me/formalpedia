-- Prove2me | Theorems.hex_f4.hex_7b.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero__b8c6f365e6a7
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero__b8c6f365e6a7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:54:35.454082+00:00
-- url     : https://prove2.me/theorems/f47bcedd-f7db-5228-8353-0567016f59d5
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V zero  b8c6f365e6a7: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V zero  b8c6f365e6a7
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V zero  b8c6f365e6a7 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V zero  b8c6f365e6a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L29-L32

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_54.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_AdelicCharacterLocalNontrivial
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
variable {v}

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero__b8c6f365e6a7 (ψ : AddChar (AF F) ℂ) : psiV F ψ v 0 = 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«psiV_zero'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero__b8c6f365e6a7
