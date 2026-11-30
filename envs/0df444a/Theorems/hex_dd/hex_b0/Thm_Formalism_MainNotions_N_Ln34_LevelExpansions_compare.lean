-- Prove2me | Theorems.hex_dd.hex_b0.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_compare
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.compare
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:48.943385+00:00
-- url     : https://prove2.me/theorems/ddb04b38-822e-5423-a34a-9a03b227ffd3
-- title:
--   Level Expansions: compare
-- statement:
--   The Level Expansions construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/TmulMkLMemInvLOfValAtMemFilC.lean#L302-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/TmulMkLMemInvLOfValAtMemFilC.lean#L302-L381

import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
import Definitions.hex_c1.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PiNSOfPi
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
open Formalism.MainNotions.N.Ln34.UnivLinkPf PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ : ℕ} {c : ZMod n}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
variable (hfr : IsFrame W Pt π' Eπ h' M σ c α β) (hc1 : IsCrys PD T₁.ρ) (hc2 : IsCrys PD T₂.ρ)
    (hj1 : ∀ τ, JumpsInV PD T₁.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hj2 : ∀ τ, JumpsInV PD T₂.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hMF1 : ModelF W T₁ Pt π' Eπ h' M c α β) (hMF2 : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M)
include hfr hc1 hc2 hj1 hj2 hMF1 hMF2

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.compare {ρ : ℕ} (hW : WKill W F ρ) (hNL : NinLam W T₁ Eπ h') (V₂ : ValH W T₂ Pt π' c)
    (hEu : IsUnit (algebraMap (LetA O n) W.EE Eπ)) (hh : 1 ≤ h')
    (hE : ∀ τ ζ, Pt c ζ τ → ∃ e₁ : PowerSeries LL, W.lev c ζ Eπ = X * e₁ ∧ constantCoeff e₁ ≠ 0)
    {f₀ : W.EE} {a₀ : LetA O n} (hea : (letE c : LetA O n) * a₀ = a₀)
    (hΛ : algebraMap (LetA O n) W.EE (Eπ ^ h') * f₀ = algebraMap (LetA O n) W.EE a₀)
    (x : W.DD T₂) (hx : x ∈ NcS W T₂ (c - 1)) (hN : f₀ ⊗ₜ mkL W T₂ π' c x hx ∈ NL W T₂ Pt π' Eπ h' c) :
    ∃ (m : ℕ) (a : Fin m → ↥W.AΔ) (y : Fin m → W.DD T₁), (∀ j, y j ∈ NcS W T₁ (c - 1)) ∧
      (∀ τ ζ, Pt c ζ τ → Gd (Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T₁ τ) h' (fun j => evA W c ζ (a j))
        (fun j => valAt W T₁ c ζ (y j))) ∧
      ∀ τ ζ, Pt c ζ τ → ∀ i ≤ h', ∑ j, coeff i (evA W c ζ (a j)) • valAt W T₂ c ζ (W.map F (y j)) =
        coeff i (C ((PD.p : LL) ^ (ρ + 2 * σ)) * W.lev c ζ a₀) • valAt W T₂ c ζ x := by sorry
