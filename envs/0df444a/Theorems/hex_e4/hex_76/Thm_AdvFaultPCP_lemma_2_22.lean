-- Prove2me | Theorems.hex_e4.hex_76.Thm_AdvFaultPCP_lemma_2_22
-- name    : AdvFaultPCP.lemma_2_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:30.744174+00:00
-- url     : https://prove2.me/theorems/e47638e3-10c2-5f07-85e2-1ec1381d98fa
-- title:
--   Lemma 2.22: sequential composition of fault-detecting gadgets (mending if the first is)
-- statement:
--   For $i\in[2]$ let $(\mathcal R^i,\mathcal E^i_{run},D^i_{in},D^i_{out},\mathcal E^i_{det})$ be a fault-detecting gadget for $\bar{\mathcal O}^i$ using space $N_i\subseteq N$ and time $T_i$, where the output dits of $\mathcal R^1$ are the input dits of $\mathcal R^2$ and $D^1_{out}=D^2_{in}$. Then $(\mathcal R^2\circ\mathcal R^1,\mathcal E^1_{run}\sqcup\mathcal E^2_{run},D^1_{in},D^2_{out},\mathcal E^1_{det}\sqcup\mathcal E^2_{det})$, with the families of the second gadget placed at timesteps $T_1+1,\dots,T_1+T_2$, is a fault-detecting gadget for $\bar{\mathcal O}^2\circ\bar{\mathcal O}^1=\{O_2\circ O_1\}$ using space $N$ and time $T_1+T_2$. If the first gadget is mending, so is the composition.
--
--   Differences from the source:
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - encoding: families of bad sets E subset 2^{N^{sqcup T}} → families of finite subsets of N x N with the hypothesis WithinTimes (all times in 1..T); reason: the paper types the families by the circuit's own timesteps; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 2.22, p. 20

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 2.22 (sequential composition; arXiv:2608.16860v1, pp. 20-21). Let
`(R^i, ℰ^i_run, D^i_in, D^i_out, ℰ^i_det)` be a fault-detecting gadget for `Ō^i` using space
`N_i ⊆ N` and time `T_i`, `i = 1, 2`, where the output dits of `R¹` are the input dits of `R²` and
`D¹_out = D²_in` (here: both gadgets use the decorated code `D2` on the dits labelled by `e2`).
Then `(R² ∘ R¹, ℰ¹_run ⊔ ℰ²_run, D¹_in, D²_out, ℰ¹_det ⊔ ℰ²_det)` is a fault-detecting gadget for
`Ō² ∘ Ō¹` using space `N` and time `T₁ + T₂`; if the first gadget is mending, so is the
composition. The families of `R²` are placed at timesteps `T₁ + 1, …, T₁ + T₂`. -/
theorem lemma_2_22 {F N ι1 ι2 ι3 M1 M2 M3 : Type*} [Field F] [Fintype F] [Fintype N]
    (R1 R2 : Circuit F N) (e1 : ι1 → N) (e2 : ι2 → N) (e3 : ι3 → N)
    (E1run E1det E2run E2det : Set (Finset (N × ℕ)))
    (D1 : DCode F ι1 M1) (D2 : DCode F ι2 M2) (D3 : DCode F ι3 M3)
    (O1 : Set (M1 → M2)) (O2 : Set (M2 → M3))
    (hw1 : WithinTimes E1run R1.T) (hw1' : WithinTimes E1det R1.T)
    (hw2 : WithinTimes E2run R2.T) (hw2' : WithinTimes E2det R2.T)
    (h1 : IsFDGadget R1 e1 e2 E1run D1 D2 E1det O1)
    (h2 : IsFDGadget R2 e2 e3 E2run D2 D3 E2det O2) :
    IsFDGadget (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run) D1 D3
        (E1det ∪ shiftFam R1.T E2det) {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = o2 ∘ o1} ∧
      (IsMending R1 e1 e2 E1run D2 E1det O1 →
        IsMending (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run) D3
          (E1det ∪ shiftFam R1.T E2det) {o | ∃ o1 ∈ O1, ∃ o2 ∈ O2, o = o2 ∘ o1}) := by sorry

end AdvFaultPCP
