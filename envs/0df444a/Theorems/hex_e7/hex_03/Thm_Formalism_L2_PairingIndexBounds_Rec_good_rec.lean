-- Prove2me | Theorems.hex_e7.hex_03.Thm_Formalism_L2_PairingIndexBounds_Rec_good_rec
-- name    : Formalism.L2.PairingIndexBounds.Rec.good_rec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:41.672196+00:00
-- url     : https://prove2.me/theorems/e703800e-7bfd-5117-9b73-637d728646de
-- title:
--   Rec: good rec
-- statement:
--   The Rec construction uses the good rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/MovesComposeOfParts.lean#L29-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/MovesComposeOfParts.lean#L29-L93

import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.PairingIndexBounds.Rec.good_rec (hA : HfIntRec) (hB : SelfDualRec) (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
    (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0) (N N' : ℕ)
    (L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L₀' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hAdm : admitted D N N' L₀ L₀') (u : D.host.E) (hu1 : u * D.host.conj u = 1) :
    IsSemiChar (HfS D (tor0 D cc δ) N N') ((ccE D cc • sMod u (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N'))
        (al D (tor0 D cc δ)) ∧
    IsSemiChar (HfS D (tor0 D cc δ) N N') ((ccE D cc • sMod u⁻¹ (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N'))
        (al D (tor0 D cc δ)) ∧
    ∀ (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
      admitted D N N' L L' →
      (∀ y ∈ ccE D cc • YYl D L L', ∃ a ∈ ccE D cc • YYl D L L' ⊓ ccE D cc • sMod u (YYl D L₀ L₀'),
        ∃ b ∈ ccE D cc • YYl D L L' ⊓ ccE D cc • sMod u⁻¹ (YYl D L₀ L₀'), y = a + b) →
      (∀ a ∈ ccE D cc • sMod u (YYl D L₀ L₀'), ∀ b ∈ ccE D cc • sMod u⁻¹ (YYl D L₀ L₀'),
        a + b ∈ ccE D cc • YYl D L L' → a ∈ ccE D cc • YYl D L L') →
      GoodLat (HfS D (tor0 D cc δ) N N') (al D (tor0 D cc δ))
        ((ccE D cc • sMod u (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N'))
        ((ccE D cc • sMod u⁻¹ (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N')) (La D (tor0 D cc δ) L L') := by sorry
