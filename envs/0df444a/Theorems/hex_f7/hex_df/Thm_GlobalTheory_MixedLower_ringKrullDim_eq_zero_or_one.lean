-- Prove2me | Theorems.hex_f7.hex_df.Thm_GlobalTheory_MixedLower_ringKrullDim_eq_zero_or_one
-- name    : GlobalTheory.MixedLower.ringKrullDim_eq_zero_or_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:53:01.698481+00:00
-- url     : https://prove2.me/theorems/f7dfe1a8-dff8-5528-a6ae-f7c20ffbb955
-- title:
--   Mixed Lower: ring Krull Dim eq zero or one
-- statement:
--   The Mixed Lower construction uses the ring Krull Dim eq zero or one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorLocalEquation.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorLocalEquation.lean#L18-L33

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_98.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealOfFlatStalkPullbackStatement
import Definitions.hex_95.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBaseStatement
import Definitions.hex_fe.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupStalkEtaleResidueUnramStatement
import Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStalkIdealOfCodimOneStatement
import Definitions.hex_96.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdealPowComapPrincipalStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdealEqTopDimZeroStatement
import Definitions.hex_6c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupBoundaryDivisorCartierStatement
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLocalEquation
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.MixedLower

theorem GlobalTheory.MixedLower.ringKrullDim_eq_zero_or_one {A : Type} [CommRing A] [Nontrivial A] (h : ringKrullDim A ≤ 1) :
    ringKrullDim A = 0 ∨ ringKrullDim A = 1 := by sorry
