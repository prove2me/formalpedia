-- Prove2me | Theorems.hex_ee.hex_a0.Thm_Formalism_MainNotions_BridgeLemma_statement_of_local_block_conditions
-- name    : Formalism.MainNotions.BridgeLemma.statement_of_local_block_conditions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:56.643132+00:00
-- url     : https://prove2.me/theorems/eea0cf08-7953-54e5-b382-704b4d4afd4f
-- title:
--   Bridge Lemma: statement of local block conditions
-- statement:
--   The Bridge Lemma construction uses the statement of local block conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L498-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L498-L506

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.statement_of_local_block_conditions {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ)
    (h6 : adm6 D) (h7 : adm7 D)
    (h : 4 * D.R.rS + 8 ≤ D.R.k →
      ∃ (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
        (hA : ∀ p, Agree δ M p), G2 δ M (X δ M hA) cN ∧
        (∀ m s, 1 ≤ s → m + s ≤ D.R.rS + 1 → LocalModelsAtRemainingPrimes δ M m s)) : aux₃ D X cN := by sorry
