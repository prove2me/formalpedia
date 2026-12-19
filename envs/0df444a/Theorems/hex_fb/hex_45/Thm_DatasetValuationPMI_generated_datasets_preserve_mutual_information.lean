-- Prove2me | Theorems.hex_fb.hex_45.Thm_DatasetValuationPMI_generated_datasets_preserve_mutual_information
-- name    : DatasetValuationPMI.generated_datasets_preserve_mutual_information
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:27:18.975763+00:00
-- url     : https://prove2.me/theorems/fb453f1c-2b18-5295-aae4-0e63338b95a2
-- title:
--   Proposition F.1 (corrected: XOR-indexed recoverable generator)
-- statement:
--   For any finite pair of correlated latent proportions, if the two labeled datasets are generated independently through their respective latent-to-dataset channels and each dataset deterministically reveals its own latent proportion, then the mutual information of the generated datasets equals the mutual information of the latent proportions.
--
--   Differences from the source:
--   - correction: the Appendix F last-bit expression binds j in its XOR but prints L_D(i) → Lean's XOR completion uses every prefix label and enforces deterministic recovery; reason: the adjacent sentence says the XOR sum of L_D reveals r_D, which the repeated-i reading does not guarantee.
--   - generalization: the source uses a two-point support chosen from {0.1,…,0.9} and particular labeled-image samplers → Lean allows arbitrary finite latent and dataset types with the same independent-channel and deterministic-recovery properties; reason: choosing the source's proportions and image channels specializes the theorem to the complete printed benchmark.
-- source:
--   arXiv:2405.18253v4, Proposition F.1, p. 43

import Definitions.hex_6b.hex_ca.Def_DatasetValuationPMI_GeneratedDataset

namespace DatasetValuationPMI

/-- Proposition F.1: the independently generated, latent-recovering datasets preserve exactly
the mutual information of their correlated proportions. -/
theorem generated_datasets_preserve_mutual_information
    {RD RT D T : Type*} [Fintype RD] [Fintype RT] [Fintype D] [Fintype T]
    [Nonempty RD] [Nonempty RT] [Nonempty D] [Nonempty T]
    (B : GeneratedDatasetBenchmark RD RT D T) :
    finiteMutualInformation (generatedDatasetJoint B) =
      finiteMutualInformation (latentProportionJoint B) := by sorry

end DatasetValuationPMI
