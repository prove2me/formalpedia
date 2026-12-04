-- Prove2me | Theorems.hex_ec.hex_62.Thm_P2M_GlobalTheory_TwU_LawAll_comm2__9cc02a91bc51
-- name    : P2M_GlobalTheory_TwU_LawAll_comm2__9cc02a91bc51
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:41.818713+00:00
-- url     : https://prove2.me/theorems/ec62e19a-9e17-5c01-8205-73f5b990d4e4
-- title:
--   P2 M Global Theory Tw U Law All comm2  9cc02a91bc51: P2 M Global Theory Tw U Law All comm2  9cc02a91bc51
-- statement:
--   The P2 M Global Theory Tw U Law All comm2  9cc02a91bc51 construction uses the P2 M Global Theory Tw U Law All comm2  9cc02a91bc51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L509-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L509-L522

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
variable (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
  (fd : FData X D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (cS : ℂ_[p])
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)

theorem P2M_GlobalTheory_TwU_LawAll_comm2__9cc02a91bc51 (hLP : LamPos X E pos lam ρ) (j : ℕ) (La' : X.Lt (j + 1))
    (e : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E) (he : e * star e = 1) (g : MvPowerSeries (X.ZA j) ℂ_[p]) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    SA X ℂ_[p] j (eGL' X ρ e he) (linSub (vMat ℂ_[p] fd cS j La') g) =
      linSub (vMat ℂ_[p] fd cS j La') (linSub (fun x y => rMat cc δ lam e (kapOf X pos j x) (kapOf X pos j y)) g) := by sorry

alias «GlobalTheory».«TwU».«LawAll».«comm2'» := P2M_GlobalTheory_TwU_LawAll_comm2__9cc02a91bc51
