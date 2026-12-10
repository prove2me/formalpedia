-- Prove2me | Theorems.hex_f4.hex_0b.Thm_P2M_Formalism_L2_Col_fv_tie__f4f4cdfcf91c
-- name    : P2M_Formalism_L2_Col_fv_tie__f4f4cdfcf91c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:47:53.865474+00:00
-- url     : https://prove2.me/theorems/f40b0bfd-af97-5a85-b9b8-4ae31d2e4f4b
-- title:
--   P2 M Formalism L2 Col fv tie  f4f4cdfcf91c: P2 M Formalism L2 Col fv tie  f4f4cdfcf91c
-- statement:
--   The P2 M Formalism L2 Col fv tie  f4f4cdfcf91c construction uses the P2 M Formalism L2 Col fv tie  f4f4cdfcf91c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L142-L150

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)

theorem P2M_Formalism_L2_Col_fv_tie__f4f4cdfcf91c (y : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) (hyU : y ∈ UAd hc n) (d : DecoSet X.E n (Pr.vT u) Pr.vGs)
    (hd : decoOfD n (Pr.vT u) Pr.vGs c₀ y = d) (P : Pr.vT u) (z : Sp X.E n) (hzL : z ∈ d.1.Lsh)
    (ht : (((bc (prV (E := X.E) (tieEV hc hX hPr u P).1) y)⁻¹ :
          GL (Fin n) (X.E ⊗[X.F] (tieEV hc hX hPr u P).1.adicCompletion X.F)).1 *ᵥ
        fun a => inclE (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (z a)) ∈
      baseDualV hc n (Pr.vT u) (tieEV hc hX hPr u P).1) :
    d.1.f P z = fvMe hc hX hPr u c₀ P (fLoc hc n (Pr.vT u) (tieEV hc hX hPr u P).1 ⟨_, ht⟩) := by sorry

alias «Formalism».«L2».«Col».«fv_tie₁» := P2M_Formalism_L2_Col_fv_tie__f4f4cdfcf91c
