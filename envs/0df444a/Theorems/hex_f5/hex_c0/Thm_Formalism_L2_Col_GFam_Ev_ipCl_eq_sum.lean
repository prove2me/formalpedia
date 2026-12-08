-- Prove2me | Theorems.hex_f5.hex_c0.Thm_Formalism_L2_Col_GFam_Ev_ipCl_eq_sum
-- name    : Formalism.L2.Col.GFam.Ev.ipCl_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:19:09.473563+00:00
-- url     : https://prove2.me/theorems/f5c08b10-4ba0-59b2-b19e-aa1fa8e0a9ee
-- title:
--   Ev: ip Cl eq sum
-- statement:
--   The Ev construction uses the ip Cl eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L246-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L246-L250

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)

theorem Formalism.L2.Col.GFam.Ev.ipCl_eq_sum (h : F.Ok) (Φ Ψ : F.Cl → E.Y → ℂ) :
    E.ipCl h Φ Ψ = ∑ b, (E.mem b).ipCl (h b) (E.part b Φ) (E.part b Ψ) := by sorry
