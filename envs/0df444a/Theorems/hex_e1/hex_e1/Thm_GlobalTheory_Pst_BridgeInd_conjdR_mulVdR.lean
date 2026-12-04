-- Prove2me | Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Pst_BridgeInd_conjdR_mulVdR
-- name    : GlobalTheory.Pst.BridgeInd.conjdR_mulVdR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:34:20.227674+00:00
-- url     : https://prove2.me/theorems/e1e16e65-f73f-5a38-bb4d-e29491fa16b7
-- title:
--   Bridge Ind: conjd R mul Vd R
-- statement:
--   The Bridge Ind construction uses the conjd R mul Vd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L256-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L256-L270

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.Pst.BridgeInd.conjdR_mulVdR {K K' : FinExt l} (g : GQ l) (c : ↥K.1) (c' : ↥K'.1) (hc : (c' : Om l) = g c)
    (x : V ⊗[ℚ_[l]] P.R.BdR) :
    conjdR P LL V g (mulVdR (K := ↥K.1) (BdR := P.R.BdR) (V := V) (LL := LL) c x) =
      mulVdR (K := ↥K'.1) (BdR := P.R.BdR) (V := V) (LL := LL) c' (conjdR P LL V g x) := by sorry
