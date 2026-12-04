-- Prove2me | Theorems.hex_e6.hex_88.Thm_GlobalTheory_T_exists_finiteIdeleChar_at_determinantRoots
-- name    : GlobalTheory.T.exists_finiteIdeleChar_at_determinantRoots
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:30:55.699894+00:00
-- url     : https://prove2.me/theorems/e6883851-b576-5eec-adc1-9c04687e20a0
-- title:
--   T: exists finite Idele Char at determinant Roots
-- statement:
--   The T construction uses the exists finite Idele Char at determinant Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteIdeleCharAtDeterminantRootsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteIdeleCharAtDeterminantRootsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRoots
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_55.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finiteIdeleChar_at_determinantRoots : ∀ (D : D7) (V : HSp D) (c : (AE D)ˣ →* Circle), (∀ a, c (idF D a) = 1) → (∀ x : (AE D)ˣ, finPart D (x : AE D) = 1 → c x = 1) → ∃ xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ, ∀ (g : GA D V) (x : (AE D)ˣ), IsDetRoot V g x → ((xi (Matrix.GeneralLinearGroup.det (finHom V g)) : ℂˣ) : ℂ) = ((c x : Circle) : ℂ) := by sorry
