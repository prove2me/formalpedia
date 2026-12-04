-- Prove2me | Theorems.hex_f2.hex_4e.Thm_GlobalTheory_LvT_Built_Model_KerInh_polOf_one
-- name    : GlobalTheory.LvT.Built.Model.KerInh.polOf_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:17:23.323388+00:00
-- url     : https://prove2.me/theorems/f24ec23d-4845-5bd4-9f44-9cbd3f8acec4
-- title:
--   Ker Inh: pol Of one
-- statement:
--   The Ker Inh construction uses the pol Of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L262-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L262-L286

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
variable {D : D7} {u : D.what₂.Word} (B : Dat D u)

theorem GlobalTheory.LvT.Built.Model.KerInh.polOf_one {ι : Type} [Fintype ι] {n : ℕ} (G : ι → Matrix (Fin n) (Fin n) ℂ) (o : Frames G) (ho : ∀ τ, o.1 τ = 1)
    (s e : ι → ℤ) (h : ∀ τ, 0 ≤ s τ + e τ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    MvPolynomial.aeval (id1 (R := ℂ)) (polOf G 0 o (fun y => (∏ τ, deFr y τ ^ e τ) * fnOf G s 1 P y)) = MvPolynomial.aeval (id1 (R := ℂ)) P := by sorry
