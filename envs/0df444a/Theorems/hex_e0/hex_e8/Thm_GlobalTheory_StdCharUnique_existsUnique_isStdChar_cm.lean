-- Prove2me | Theorems.hex_e0.hex_e8.Thm_GlobalTheory_StdCharUnique_existsUnique_isStdChar_cm
-- name    : GlobalTheory.StdCharUnique.existsUnique_isStdChar_cm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:58:13.591782+00:00
-- url     : https://prove2.me/theorems/e0e8348c-de00-5563-8abb-0c3bee7cc967
-- title:
--   Std Char Unique: exists Unique is Std Char cm
-- statement:
--   The Std Char Unique construction uses the exists Unique is Std Char cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L65-L69

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
open GlobalTheory GlobalTheory.StdCharUnique
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.StdCharUnique.existsUnique_isStdChar_cm :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
      (σ : E →ₐ[F] E), IsCMExt F E σ → (∀ x : E, star x = σ x) → Formalism.HermitianLatticesTheory.IsCMUnram E →
      ∃! ψ₀ : AddChar (AF F) ℂ, IsStdChar F ψ₀ := by sorry
