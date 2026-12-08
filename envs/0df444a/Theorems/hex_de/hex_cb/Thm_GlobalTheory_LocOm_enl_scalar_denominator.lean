-- Prove2me | Theorems.hex_de.hex_cb.Thm_GlobalTheory_LocOm_enl_scalar_denominator
-- name    : GlobalTheory.LocOm.enl_scalar_denominator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:31:45.450436+00:00
-- url     : https://prove2.me/theorems/decb9c7c-3098-5665-8638-68eab097691f
-- title:
--   Loc Om: enl scalar denominator
-- statement:
--   The Loc Om construction uses the enl scalar denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsScalarPreservesIntegralMatricesSubst.lean#L29-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsScalarPreservesIntegralMatricesSubst.lean#L29-L54

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsScalarPreservesIntegralMatricesSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
noncomputable section
open GlobalTheory GlobalTheory.LocOm

theorem GlobalTheory.LocOm.enl_scalar_denominator : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (gk : GL Y' k) (hk : GL Y k), ∃ c : kˣ, ∀ zk : GL Y k, (zk : Matrix Y Y k) = (c : k) • (1 : Matrix Y Y k) → Enl gk (hk * zk⁻¹) ∧ Enl (1 : GL Y' k) zk⁻¹ := by sorry
