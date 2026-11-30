-- Prove2me | Theorems.hex_f5.hex_59.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_form_pos__ff007ab28744
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_form_pos__ff007ab28744
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:28.975711+00:00
-- url     : https://prove2.me/theorems/f559536e-51bb-516f-95c6-368d65665a83
-- title:
--   P2 M Formalism L2 Global Theory Theory Trace Integrality LT form pos  ff007ab28744: P2 M Formalism L2 Global Theory Theory Trace Integrality LT form pos  ff007ab28744
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Trace Integrality LT form pos  ff007ab28744 construction uses the P2 M Formalism L2 Global Theory Theory Trace Integrality LT form pos  ff007ab28744 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean#L21-L22

import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Definitions.hex_4d.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTGeo
import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK) (hpos : S.IsPosDef)
include hσ hsig hpos

theorem P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_form_pos__ff007ab28744 (σ : E →+* ℂ) (x : S.V) (hx : x ≠ 0) : ∃ c : ℝ, 0 < c ∧ σ (S.hT x x) = c := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«TraceIntegrality».«LT».«form_pos'» := P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_form_pos__ff007ab28744
