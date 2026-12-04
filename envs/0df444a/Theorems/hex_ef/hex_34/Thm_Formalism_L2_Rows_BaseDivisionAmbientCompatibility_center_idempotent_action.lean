-- Prove2me | Theorems.hex_ef.hex_34.Thm_Formalism_L2_Rows_BaseDivisionAmbientCompatibility_center_idempotent_action
-- name    : Formalism.L2.Rows.BaseDivisionAmbientCompatibility.center_idempotent_action
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:47:49.751879+00:00
-- url     : https://prove2.me/theorems/ef342eb0-2f5b-5198-835c-7e7a2240e620
-- title:
--   Base Division Ambient Compatibility: center idempotent action
-- statement:
--   The Base Division Ambient Compatibility construction uses the center idempotent action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/CenterIdempotentAction.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/CenterIdempotentAction.lean#L121-L125

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef
variable {D : D7} {Gp : Type} [Group Gp] [Fintype Gp] {Pl0 T : Type} {A : FamIn D.what₂.LL Gp Pl0 T D.R.m}
  {Y : DivX D} {p0 : BaseLevelRowSide D} {a0 : AmbForm D p0.s} {P0 : Subgroup Gp} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup Gp}
  {ψs : Ps →* D.what₂.LLˣ} {Zs : DefSub A.fam.amb} {S0 : IndefData (A.side P0 ψ0 Zs)} {S1 : IndefData (A.side Ps ψs Zs)}
  {Dc : DefCols (A.side Ps ψs Zs)} {Sp : SPer Dc} {C : ColData Dc Sp S1}
  {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin (Dc.a u) → D.what₂.LL)} {I : DivisionCompatibilityData D A P0 ψ0 Ps ψs Zs S0 S1 p0 Dc}
  {JA : AmbIds D A p0.s a0 P0 ψ0 I.tup} {JM : MjHIds D A Y S0}

theorem Formalism.L2.Rows.BaseDivisionAmbientCompatibility.center_idempotent_action (H : BaseDivisionAmbientCompatibility D A Y p0 a0 P0 ψ0 Ps ψs Zs S0 S1 C NuC I JA JM) (t : T)
    (h : D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))) (x : Fin (rDim D A P0 ψ0 t) → D.what₂.LL) :
    p0.s.cen (I.tup t) ⟨D.ntypes.e0, h⟩ (I.jA0 t x) = p0.s.eOp (I.tup t) (I.jA0 t x) := by sorry
