-- Prove2me | Theorems.hex_dc.hex_8d.Thm_Formalism_L2_Col_GSD_Ev_toFam_ipCl
-- name    : Formalism.L2.Col.GSD.Ev.toFam_ipCl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:38:47.848217+00:00
-- url     : https://prove2.me/theorems/dc8def57-fadb-5911-94df-69efea803b46
-- title:
--   Ev: to Fam ip Cl
-- statement:
--   The Ev construction uses the to Fam ip Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L365-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L365-L368

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)

theorem Formalism.L2.Col.GSD.Ev.toFam_ipCl (h : S.Ok) (Φ Ψ : S.toFam.Cl → E.Y → ℂ) :
    E.toFam.ipCl (S.toFam_ok h) Φ Ψ = E.ipCl h (fun c => Φ ⟨(), c⟩) (fun c => Ψ ⟨(), c⟩) := by sorry
