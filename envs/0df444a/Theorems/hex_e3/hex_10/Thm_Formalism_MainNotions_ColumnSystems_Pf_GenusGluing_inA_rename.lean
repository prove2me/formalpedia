-- Prove2me | Theorems.hex_e3.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_inA_rename
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.inA_rename
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:04:46.449768+00:00
-- url     : https://prove2.me/theorems/e3102adc-6e30-55d6-8d5c-7ae77279cacc
-- title:
--   Genus Gluing: in A rename
-- statement:
--   The Genus Gluing construction uses the in A rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L94-L101

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O]

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.inA_rename {σ τ : Type} (φ : σ → τ) (P : MvPolynomial σ (KK O)) (h : InA P) : InA (rename φ P) := by sorry
