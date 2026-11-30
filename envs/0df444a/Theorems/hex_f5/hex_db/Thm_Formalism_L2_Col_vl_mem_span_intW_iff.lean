-- Prove2me | Theorems.hex_f5.hex_db.Thm_Formalism_L2_Col_vl_mem_span_intW_iff
-- name    : Formalism.L2.Col.vl_mem_span_intW_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:00:46.759866+00:00
-- url     : https://prove2.me/theorems/f5db4e73-9c13-50e0-9001-1be34686bb6f
-- title:
--   Col: vl mem span int W iff
-- statement:
--   The Col construction uses the vl mem span int W iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwG.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwG.lean#L20-L47

import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
include hval

theorem Formalism.L2.Col.vl_mem_span_intW_iff (w : Pl.Pl) (A : Submodule (𝓞 K) V) (x : V) :
    x ∈ Submodule.span (intW Pl w) (A : Set V) ↔ x ∈ localization₂ (pw w).asIdeal A := by sorry
