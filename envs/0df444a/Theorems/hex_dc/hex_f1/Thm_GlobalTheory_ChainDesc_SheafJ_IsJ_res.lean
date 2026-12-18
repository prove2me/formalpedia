-- Prove2me | Theorems.hex_dc.hex_f1.Thm_GlobalTheory_ChainDesc_SheafJ_IsJ_res
-- name    : GlobalTheory.ChainDesc.SheafJ.IsJ.res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:59:25.252659+00:00
-- url     : https://prove2.me/theorems/dcf1cf21-1708-5703-a597-a7afd79675cc
-- title:
--   Is J: res
-- statement:
--   The Is J construction uses the res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueQuasicoherent.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueQuasicoherent.lean#L50-L58

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_f6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfBasis
import Definitions.hex_12.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherent
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.SheafJ
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} {M : Λ →+* Matrix (Fin h) (Fin h) ℤ}
  {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)} {Q : AM B Λ} {t : E 0 ⟶ Q.V}

theorem GlobalTheory.ChainDesc.SheafJ.IsJ.res {W W' : B.X.Opens} (hle : W' ≤ W) {D : ChainOn p h o Lie Om π γ W} {D' : ChainOn p h o Lie Om π γ W'}
    (hD : Fits ι D) (r : ResMap hle D D') {φ : Γ(Lie.V, W) →ₗ[Γ(B.X, W)] Γ(Q.V, W)}
    {φ' : Γ(Lie.V, W') →ₗ[Γ(B.X, W')] Γ(Q.V, W')} (hφ : IsJ ι t D φ) (hφ' : IsJ ι t D' φ') (s : Γ(Lie.V, W)) :
    φ' (resM Lie.V hle s) = resM Q.V hle (φ s) := by sorry
