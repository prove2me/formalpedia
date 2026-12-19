-- Prove2me | Theorems.hex_e7.hex_dc.Thm_GlobalTheory_T_exists_ordinary_normal_form_unramified_source
-- name    : GlobalTheory.T.exists_ordinary_normal_form_unramified_source
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:26:49.846114+00:00
-- url     : https://prove2.me/theorems/e7dc6efd-9d39-5172-a6e6-20b5dca2ffc7
-- title:
--   T: exists ordinary normal form unramified source
-- statement:
--   The T construction uses the exists ordinary normal form unramified source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrdinaryNormalFormUnramifiedSourceStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrdinaryNormalFormUnramifiedSourceStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrdinaryNormalFormUnramifiedSource
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_VanishOrdL
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_aa.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrdinaryNormalFormUnramifiedSourceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ordinary_normal_form_unramified_source : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (W : R2 Ω l), l ≠ 2 → 1 ≤ e → admitted ι e W → SrcL ι e W → ∃ (S : Finset Pl) (A : ValuationSubring Ω) (W' : R2 Ω l) (g : Newform (2 * e + 1)), RepIso W W' ∧ Nf e S A W' ∧ SrcUr ι e A W' g := by sorry
