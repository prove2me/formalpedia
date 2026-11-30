-- Prove2me | Theorems.hex_e2.hex_70.Thm_Auto_aux_rv_complex_line_integrable_schwartz
-- name    : Auto.aux_rv_complex_line_integrable_schwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:35.899278+00:00
-- url     : https://prove2.me/theorems/e2709188-9c5c-58bf-aec3-371d424881e6
-- title:
--   Auto: aux rv complex line integrable schwartz
-- statement:
--   The Auto construction uses the aux rv complex line integrable schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4426-L4462
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4426-L4462

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_rv_complex_line_integrable_schwartz {n : ℕ}
    (ε : Fin n → Fin 2) (f : Fin n → SchwartzMap (rteRealVector n) ℂ)
    (x : rteRealVector n) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ ↦
      (scaleKernel t unitIntervalKernel s : ℂ) * ∏ i,
        (complexComponent ε (fun i x ↦ f i x) i (x + s • coordinateAxis i) : ℂ)) := by sorry
