-- Prove2me | Theorems.hex_dc.hex_c5.Thm_GlobalTheory_T_hodgeTateBasis_of_isDecompletionAtLevel
-- name    : GlobalTheory.T.hodgeTateBasis_of_isDecompletionAtLevel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:40:43.716626+00:00
-- url     : https://prove2.me/theorems/dcc53864-abad-5229-bb5d-dfe14ad32466
-- title:
--   T: hodge Tate Basis of is Decompletion At Level
-- statement:
--   The T construction uses the hodge Tate Basis of is Decompletion At Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateBasisOfIsDecompletionAtLevelStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateBasisOfIsDecompletionAtLevelStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateBasisOfIsDecompletionAtLevel
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateBasisOfIsDecompletionAtLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodgeTateBasis_of_isDecompletionAtLevel : ∀ (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ), IsActC act → IsCyc χ → ∀ (K : FinExt l), ∀ (m d : ℕ) (M U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (Dm : Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l) (J : Set ℤ), IsDec act χ K m M Dm U g → HTBasis act χ (Gj K m) M J → HTBasis act χ (Gj K m) U J := by sorry
