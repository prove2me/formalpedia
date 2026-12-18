-- Prove2me | Theorems.hex_dd.hex_e4.Thm_GlobalTheory_LevStab_int_conj
-- name    : GlobalTheory.LevStab.int_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:36.974484+00:00
-- url     : https://prove2.me/theorems/dde42ead-9acb-5c5f-9aea-2689ebe8cd41
-- title:
--   Lev Stab: int conj
-- statement:
--   The Lev Stab construction uses the int conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L118-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L118-L151

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlobLatCompanOfLev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
local notation "ιA" => Formalism.UG.inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.LevStab.int_conj (Q : HeightOneSpectrum (𝓞 E)) (B : GL (Fin N) E) (Λ : Submodule (𝓞 E) (Fin N → E)) (hΛ : Λ.FG)
    (hB : mvL B (stdAt E N Q) = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ) (g : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hg : ∀ x ∈ Λ, (g : Matrix (Fin N) (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) *ᵥ (fun l => ιA (x l)) ∈
      Formalism.L2.Herm.hatL (F := F) Λ) (i j : Fin N) :
    ∃ s ∈ Q.asIdeal.primeCompl, ιA (algebraMap (𝓞 E) E s) *
      (((ratA F B)⁻¹ * g * ratA F B : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
        Matrix (Fin N) (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) i j ∈ Formalism.L2.Herm.intAf F E := by sorry
