-- Prove2me | Theorems.hex_e2.hex_2e.Thm_GlobalTheory_T_X_nygaard_ext_comes_from_base_field
-- name    : GlobalTheory.T.X_nygaard_ext_comes_from_base_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:18:39.394209+00:00
-- url     : https://prove2.me/theorems/e22ea57d-8b9c-5cea-936f-25ea2019957c
-- title:
--   T: X nygaard ext comes from base field
-- statement:
--   The T construction uses the X nygaard ext comes from base field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XNygaardExtComesFromBaseFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XNygaardExtComesFromBaseFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseField
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_a3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.X_nygaard_ext_comes_from_base_field : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL) (hle : K.1 ≤ K'.1), K0 K' = K0 K → ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (z' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T)), z' ∈ aN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').X → ∃ z ∈ aN ((HW l).W K s LL h) T ((HW l).W K s LL h).X, ((F l).E K s LL h).tie.jD T z = toTW hle T (((F l).E K' s LL h').tie.jD (resLt (K := K) (K' := K') (LL := LL) hle T) z') := by sorry
