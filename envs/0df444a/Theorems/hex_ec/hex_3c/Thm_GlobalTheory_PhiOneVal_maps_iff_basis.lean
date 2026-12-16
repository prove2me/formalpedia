-- Prove2me | Theorems.hex_ec.hex_3c.Thm_GlobalTheory_PhiOneVal_maps_iff_basis
-- name    : GlobalTheory.PhiOneVal.maps_iff_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:37:19.976217+00:00
-- url     : https://prove2.me/theorems/ec3c32a9-0d80-5aaa-abda-4eaad28e43c9
-- title:
--   Phi One Val: maps iff basis
-- statement:
--   The Phi One Val construction uses the maps iff basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLevelPrimePhiOneEqOneIffColumns.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLevelPrimePhiOneEqOneIffColumns.lean#L33-L54

import Mathlib
import Definitions.hex_37.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColCond
import Definitions.hex_0c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLatticeComponentIntegralFrameCoordsStatement
import Definitions.hex_13.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDenomNotMemOfPrInt
import Definitions.hex_2f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitComponentIntegerResidueZeroIffMemPrimeStatement
import Definitions.hex_ff.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLevelPrimePhiOneEqOneIffColumns
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PhiOneVal
noncomputable section
open GlobalTheory GlobalTheory.PhiOneVal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PhiOneVal.maps_iff_basis {n n' : Type} [Fintype n] [DecidableEq n] (Q : Pair k n) (Q' : Pair k n') (A A' : Matrix n n k)
    (hA : A' * A = 1) (hQ : ∀ x ∈ Q.lat, ∀ r, (A *ᵥ x) r ∈ 𝒪[k]) (v : n → 𝓀[k])
    (hv : ∀ r, Q.HasVal (A' *ᵥ Pi.single r 1) (v r)) (M : Matrix n' n k) :
    Maps Q Q' M ↔ ∀ r, Q'.HasVal (M *ᵥ (A' *ᵥ Pi.single r 1)) (v r) := by sorry
