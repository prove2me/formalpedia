-- Prove2me | Theorems.hex_ee.hex_bd.Thm_Formalism_L2_Col_levPack_sameCar
-- name    : Formalism.L2.Col.levPack_sameCar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:18.313455+00:00
-- url     : https://prove2.me/theorems/eebd9628-f24e-5201-a225-c2f1314e4611
-- title:
--   Col: lev Pack same Car
-- statement:
--   The Col construction uses the lev Pack same Car property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L36-L48

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)

theorem Formalism.L2.Col.levPack_sameCar (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
    (hK : LocalLevelIsKOneAtT hc u Λ) (H : HCrd Pr n fun c => (s c).1.L) (Q : StepCrd Pr σ₀ n fun c => (s c).1.L) :
    Formalism.L2.Forms.SameCar H.hn (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb (clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.Lb
      (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Uloc (clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.Uloc
      (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.U (clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.U
      (fun c => ((levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).cls.y c).1) (fun c => ((clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).y c).1)
      (fun c t => ((levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).cls.stabI c t).1)
      (fun c t => ((clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).stabI c t).1) := by sorry
