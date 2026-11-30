-- Prove2me | Theorems.hex_ec.hex_d7.Thm_P2M_Formalism_MainNotions_N_Ln34_MLH_rep___bb36e2193fcc
-- name    : P2M_Formalism_MainNotions_N_Ln34_MLH_rep___bb36e2193fcc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:58.452165+00:00
-- url     : https://prove2.me/theorems/ecd72bfd-29b8-53be-a8f9-7d050fefa010
-- title:
--   P2 M Formalism Main Notions N Ln34 MLH rep   bb36e2193fcc: P2 M Formalism Main Notions N Ln34 MLH rep   bb36e2193fcc
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MLH rep   bb36e2193fcc construction uses the P2 M Formalism Main Notions N Ln34 MLH rep   bb36e2193fcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfH.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfH.lean#L42-L61

import Definitions.hex_97.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
import Definitions.hex_25.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfH
import Theorems.hex_b2.hex_ca.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__A_mem_A__e590d2f89110

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLH
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_MLH_rep___bb36e2193fcc {u₀ : LetA O n} (hu₀ : u₀ ∈ W.AΔ) (hΛ : u₀ * W.γA W.gamK (Eπ ^ h') = Eπ ^ h')
    (hlet : W.γA W.gamK (letE c : LetA O n) = letE c)
    {x : LA W T π' c} {m : ℕ} {a : Fin m → ↥W.AΔ} {y : Fin m → W.DD T}
    (hr : IsRepL W T π' Eπ h' c x a y) :
    IsRepL W T π' Eπ h' c (γLA W T π' c x)
      (fun j => ⟨u₀ * W.γA W.gamK (a j), W.AΔ.mul_mem hu₀ (γA_mem_AΔ W (a j).2)⟩) y := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MLH».«rep_γ» := P2M_Formalism_MainNotions_N_Ln34_MLH_rep___bb36e2193fcc
