-- Prove2me | Theorems.hex_de.hex_22.Thm_ReciprocityTheory_GeometryOfNumbersTheory_qR_crdEmb
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.qR_crdEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:39:18.16813+00:00
-- url     : https://prove2.me/theorems/de22609e-7f90-58e6-80d8-135f5c6dfce5
-- title:
--   Geometry Of Numbers Theory: q R crd Emb
-- statement:
--   The Geometry Of Numbers Theory construction uses the q R crd Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L107-L115

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.qR_crdEmb (h : HermFam K V) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) {x : V} (hx : x ∈ Submodule.span K (Set.range v))
    (w : {w : InfinitePlace K // w.IsReal}) :
    qR (gramR h v w) (fun i => (crdEmb hli x i).1 w) = (h.form w.1.embedding x x).re := by sorry
