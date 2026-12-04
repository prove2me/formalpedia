-- Prove2me | Theorems.hex_f8.hex_fe.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_ne_one__9b2931393f84
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_ne_one__9b2931393f84
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:53:34.273561+00:00
-- url     : https://prove2.me/theorems/f8fe0bcf-2d10-58be-b146-a592344751c6
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists psi V ne one  9b2931393f84: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists psi V ne one  9b2931393f84
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists psi V ne one  9b2931393f84 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists psi V ne one  9b2931393f84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L37-L39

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

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_ne_one__9b2931393f84 {σ : E →ₐ[F] E} (_hcm : IsCMExt F E σ) {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) :
    ∃ y, psiV F ψ v y ≠ 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«exists_psiV_ne_one'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_ne_one__9b2931393f84
