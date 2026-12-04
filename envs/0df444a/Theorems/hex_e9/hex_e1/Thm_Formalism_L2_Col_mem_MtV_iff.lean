-- Prove2me | Theorems.hex_e9.hex_e1.Thm_Formalism_L2_Col_mem_MtV_iff
-- name    : Formalism.L2.Col.mem_MtV_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:26:21.597775+00:00
-- url     : https://prove2.me/theorems/e9e16586-368d-55de-85ed-d89324918f9b
-- title:
--   Col: mem Mt V iff
-- statement:
--   The Col construction uses the mem Mt V iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L707-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L707-L722

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)

theorem Formalism.L2.Col.mem_MtV_iff (j : ℕ) (φ : DecoSet X.E R.nV ∅ (rowSG Pr sel mu) → VV X.K (W.lamV j)) :
    φ ∈ (mtGSD W Ch sel mu P j).EqFun ↔ ∃ hφ : φ ∈ (mtKGSD W Ch sel mu j).EqFun,
      ∀ a : ↥P.grp, unipotentRightActionFormsV W Ch sel mu j a.1 ⟨φ, hφ⟩ =
        (((P.chr a)⁻¹ : X.Kˣ) : X.K) • (⟨φ, hφ⟩ : (mtKGSD W Ch sel mu j).EqFun) := by sorry
