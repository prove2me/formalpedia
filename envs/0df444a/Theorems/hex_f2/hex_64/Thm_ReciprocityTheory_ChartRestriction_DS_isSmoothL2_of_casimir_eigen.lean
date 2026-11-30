-- Prove2me | Theorems.hex_f2.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_isSmoothL2_of_casimir_eigen
-- name    : ReciprocityTheory.ChartRestriction.DS.isSmoothL2_of_casimir_eigen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T14:31:31.927944+00:00
-- url     : https://prove2.me/theorems/f2644bec-40b8-5129-b802-a051a15ea29b
-- title:
--   DS: is Smooth L2 of casimir eigen
-- statement:
--   The DS construction uses the is Smooth L2 of casimir eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/IsSmoothL2OfCasimirEigen.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/IsSmoothL2OfCasimirEigen.lean#L32-L50

import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_a5.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ClassTwoEntries
import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.isSmoothL2_of_casimir_eigen (ε : Fin n → Bool) (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)) (c : ℂ)
    (hW : FiniteDimensional ℂ W) (hsm : ∀ w ∈ W, Formalism.REAL.SmoothOnG ε w)
    (hK : ∀ w ∈ W, ∀ i j : Fin n, ε i = ε j → ∃ w' ∈ W, ∀ g, Formalism.REAL.inUJ ε g → Formalism.REAL.Eab ε i j w g = w' g)
    (hc : ∀ w ∈ W, ∀ g, Formalism.REAL.inUJ ε g → Formalism.REAL.CasF ε w g = c * w g)
    (hL2 : ∀ w ∈ W, MemLp (fun g : Formalism.REAL.UJ ε => w (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε)) :
    ∀ w ∈ W, IsSmoothL2 ε w := by sorry
