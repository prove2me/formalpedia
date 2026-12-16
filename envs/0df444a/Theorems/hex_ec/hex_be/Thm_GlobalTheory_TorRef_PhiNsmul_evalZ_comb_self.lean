-- Prove2me | Theorems.hex_ec.hex_be.Thm_GlobalTheory_TorRef_PhiNsmul_evalZ_comb_self
-- name    : GlobalTheory.TorRef.PhiNsmul.evalZ_comb_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:26.812879+00:00
-- url     : https://prove2.me/theorems/ecbec3b2-4dd7-563a-bb46-5cc81ac8aa7d
-- title:
--   Phi Nsmul: eval Z comb self
-- statement:
--   The Phi Nsmul construction uses the eval Z comb self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorNsmul.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorNsmul.lean#L11-L16

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_c3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorNsmul
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.PhiNsmul

theorem GlobalTheory.TorRef.PhiNsmul.evalZ_comb_self {O : Type} [CommRing O] (φ : InvFun O) (n : ℕ) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] (be : LinearMap.BilinForm ℤ X) :
    (comb n φ 0 φ).evalZ be = n * φ.evalZ be := by sorry
