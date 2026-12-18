# Cross-repository release record — Bala/A131454 Lean package (2026-12-18)

| Record | Value |
| --- | --- |
| Artifact and scope | APEX-PXP-22, APEX-PXP-23, APEX-PXP-24: 54 Lean modules under `APEX/Lean/APEX/PXP/` (listed below), unchanged byte-for-byte from the source revision. Excluded: build logs, receipts, drafts, non-Lean material and every unrelated module of the source development. |
| Credit | Andrei Preece, Boris Batenin (author order as in all works). Proof search and Lean code were produced with AI assistance (the authors' APEX agent pipeline; Anthropic Claude for integration and independent replay). AI systems are not authors. |
| Rights and decision | `CLEARED_FOR_DESTINATION`: rights holder's authorization of 2026-12-18 to make proved results public (evidence held privately). No license file exists in this repository; no license grant is implied by this transfer. |
| Destination | FBS3R/FBS3R-Research-Archive (visibility: public), branch `research/fbs3r-apex`. |
| Verification and integrity | Lean 4.36.0 (611c117b), Mathlib v4.36.0 (fc4f59e5). Full `lake build` of package APEX from scratch, `APEX/ci_check.sh`: 1656 registered targets, standard axioms only (propext, Classical.choice, Quot.sound), no forbidden constructs. Declarations: `APEX/Audit/APEX_RESULTS.json` entries APEX-PXP-22/23/24. |
| Receipt | Destination commit and CI run: recorded in the merge PR. |

## SHA-256 of transferred files

| SHA-256 | Path |
| --- | --- |
| `de97d09828fec583d1a315dbaefffedd385e208403272668f6ee0ed1a375feaa` | `APEX/Lean/APEX/PXP/BalaBlockWeights.lean` |
| `e4c8b09c16235e38c2fdfc043e215c08f71fff582b6aaafb964a40f894d52116` | `APEX/Lean/APEX/PXP/BalaCombinatorialBridge.lean` |
| `f869a026a5187b1517e99370f1ce8e48c386d92138035d4cf4cdaecec5157f14` | `APEX/Lean/APEX/PXP/BalaContiguousWeights.lean` |
| `038b080636a8daab8d43248583101a61cf05877936ca3f1517f8d96a236386f8` | `APEX/Lean/APEX/PXP/BalaCutParity.lean` |
| `a63604e75c8af59cb4701bfa2ba06b891f5f0228563474ccb48b2cb082aca39a` | `APEX/Lean/APEX/PXP/BalaCutRealization.lean` |
| `9fd185423ac4a71778b4331edb1216ff10076358b2a54a2c52e95d2c102b915d` | `APEX/Lean/APEX/PXP/BalaCutTransfer.lean` |
| `152b295bf7c684af2dad30ff081fd280f90e8e1d5af27562e625a3d7667e6565` | `APEX/Lean/APEX/PXP/BalaDerivativeTransfer.lean` |
| `3978e059c1e988f4472ec5c6442142ed7af58cf8ec74fc3cf4a71faf113eb0b1` | `APEX/Lean/APEX/PXP/BalaDescentCuts.lean` |
| `e8d2201ac37e5a9db8db9f69743cf4c7ecc45a5f6d9f72026a407ed61435584f` | `APEX/Lean/APEX/PXP/BalaElevenTower.lean` |
| `7f39ac63fb8d8329f6933739a3c2edae988764a499e087edeb924f38776c1221` | `APEX/Lean/APEX/PXP/BalaExactPeriod.lean` |
| `607b3d4d61679d30696a9fa7d67c611ae74691ad4eeb757f5f240154c568f119` | `APEX/Lean/APEX/PXP/BalaExplicitModes.lean` |
| `81ecc96ea3089e3b1df73ca17dc037b368ff33fb6583069fd14035fe59f7c45a` | `APEX/Lean/APEX/PXP/BalaFirstCut.lean` |
| `693bcafcee2bf49405215acf4c197a04912aa07a4553a2580d01fa5896090c6f` | `APEX/Lean/APEX/PXP/BalaGaussKernel.lean` |
| `636d42acd293117bea04cb36c40a484280c2a835f7f27ddd0665b4e1deb0fdce` | `APEX/Lean/APEX/PXP/BalaGaussianModes.lean` |
| `c8961172f4948d462feae933c54d44cd602ff03adbe17c7bfc2f5747bc189a5d` | `APEX/Lean/APEX/PXP/BalaHomogeneousLift.lean` |
| `426aa270815bb0ee36a5f37e99465cd227f194c40d911155158fc9bedc2491f6` | `APEX/Lean/APEX/PXP/BalaInertLift.lean` |
| `3d78ed58d69901610f4bfee27a934c6bb5f47c6fba48fb15af08cb14ff838a9d` | `APEX/Lean/APEX/PXP/BalaModeFirstDifference.lean` |
| `ac2afb35babd0a5b575bc2dd397e3feb037939c46fc160e0d5d49cd44822faa9` | `APEX/Lean/APEX/PXP/BalaNilMomentTransport.lean` |
| `509c73b8a36802093f43032fe660e08dec0e8bb71a6ed744542154e04f84f265` | `APEX/Lean/APEX/PXP/BalaOddExamples.lean` |
| `17dcea86df74ecee87c6ea40bca6a28f4da08818cf6492c49021bddf192e0cd5` | `APEX/Lean/APEX/PXP/BalaOddLiftSeeds.lean` |
| `e66f087ab2651f725fdb892e124455f2c5d74a59d5613d37b610d499676e2cc9` | `APEX/Lean/APEX/PXP/BalaOddWindow.lean` |
| `df4b1815da3ed1677603fe31098396a252b41681f2228ad4b33d76d84dfe7986` | `APEX/Lean/APEX/PXP/BalaPathCount.lean` |
| `d6364358628cfce01e29271060cae584ec9ee7b090207f5dfd4bb2987a3a0a38` | `APEX/Lean/APEX/PXP/BalaPrimeModeOrder.lean` |
| `7644541cac6fa7b3623e5ec03d1a5b4b041c0643fa8defe52fc92017f92161c5` | `APEX/Lean/APEX/PXP/BalaResiduePaths.lean` |
| `77e09e6fc5e382409b2c5ac30800d5aa9fab31659c35352dabc0d7600a483dfb` | `APEX/Lean/APEX/PXP/BalaSevenCanonicalMoment.lean` |
| `9b7ece01e11ffa69cdb3cd15e5370cd4a7bb550b55a6305a85829a23ab61a874` | `APEX/Lean/APEX/PXP/BalaSevenCanonicalSparse.lean` |
| `9590bfcd8e9ca2eb153ea3e0e9e12442709905306cd5fa81de2fa9ec81a04493` | `APEX/Lean/APEX/PXP/BalaSevenExactPreperiod.lean` |
| `555361df32a0e6392c3ac941f9ea68e9a2788352d9515a565ee8c724572427a9` | `APEX/Lean/APEX/PXP/BalaSevenMixedDefinition.lean` |
| `45cbe9a839a9634d6d8dc2f56d24091fccbc83d26b32d966c33a41b04aef3d09` | `APEX/Lean/APEX/PXP/BalaSevenMomentClasses.lean` |
| `cc837474cabd67fc2a5f45bb0e78be928889b5936618d6d84d1df9d8ac23945b` | `APEX/Lean/APEX/PXP/BalaSevenProjection.lean` |
| `e90c51969615875846cb4caca85d2554c94d127fc1a9dde87757791859e801b1` | `APEX/Lean/APEX/PXP/BalaSevenPruning.lean` |
| `5b6fa709ea7da3ed28775d298a021ab4d69f21049a62dc6d811c73a483e58565` | `APEX/Lean/APEX/PXP/BalaSevenSparseCertificate.lean` |
| `12f6086fdc84bb84e6af504253fe7644b01bf56f0d1d3b4a07735f6bda6f2417` | `APEX/Lean/APEX/PXP/BalaSharpLift.lean` |
| `0c517c0e853351735f154672f4b46b3baa3e306de670b88b851a6e6b1ae834f8` | `APEX/Lean/APEX/PXP/BalaSmallClassification.lean` |
| `3fb332ab36d50713b4f4f0ee8bd44ea0beac02a6939370b9b0a1a99fb8a9fa52` | `APEX/Lean/APEX/PXP/BalaSortedBlocks.lean` |
| `e4b5177afe62d05149e529d78bc6c12eabad361c755594d2f1b47da9cfe36f7f` | `APEX/Lean/APEX/PXP/BalaSplitCRT.lean` |
| `9d7aae5ebb0887100aae7a70b48ee3cda311087d31eb1d97d11eed44236dc373` | `APEX/Lean/APEX/PXP/BalaSplitShift.lean` |
| `753b9f109a076d2a59b39ad458138068c9c51ce517847a8ac1aaad90bd529d00` | `APEX/Lean/APEX/PXP/BalaSplitTower.lean` |
| `ab53048742a184e6a8c18a225581bb060ec51751adba94ac9bd4ba33312e77cd` | `APEX/Lean/APEX/PXP/BalaThreeDenominatorBridge.lean` |
| `93fc5f160ca6030660851274f4e485d82068573835039e243444871ec9480141` | `APEX/Lean/APEX/PXP/BalaThreeMixedPreperiod.lean` |
| `4a27206d63386154ac939e202a20593bfbf5aff46088f2e51f69d42ee8431fd9` | `APEX/Lean/APEX/PXP/BalaThreeMoment.lean` |
| `5a0d84226b8f0e44d23a95553966c10471567901646a2afc5ffb38f08d7d0e1b` | `APEX/Lean/APEX/PXP/BalaThreeNilpotentCertificate.lean` |
| `a7a6576e7442d5efaf94ef93d2136499806ffb9e7885b0e4e672d027e938b698` | `APEX/Lean/APEX/PXP/BalaThreeProjection.lean` |
| `0eeb8fbcad827db71c78fe37e58fcb8f744265d83dbe26487e2a94f723646fe5` | `APEX/Lean/APEX/PXP/BalaTransferCoeff.lean` |
| `3253de51f27e13945c9d23323b1ec258621fa64ed889617dfd3a8245289c3513` | `APEX/Lean/APEX/PXP/BalaTwoAdicBinomial.lean` |
| `612873af7e27b019872605ecb487239a5108acfd38270ea38750b0829f0cf19e` | `APEX/Lean/APEX/PXP/BalaTwoAdicRec.lean` |
| `ac06ad0afd43c35dc2dd46505e622a490b7c1a72a347e6574440dada0bf41dc5` | `APEX/Lean/APEX/PXP/BalaTwoAdicShift.lean` |
| `a555e0d80a565de4554572ab3af794738148244b6e4c9594a465ea2d888c1a0f` | `APEX/Lean/APEX/PXP/BalaUniversalPeriod.lean` |
| `df94ea83602b78a01180cb5328cbb86d3972abb5381cdef41fd5b3ff8c584757` | `APEX/Lean/APEX/PXP/ExactPeriod.lean` |
| `02a924335d6634210eb1b7f8a26c343e18af1e3dcb6c2cc2a4d4be5c5488d29b` | `APEX/Lean/APEX/PXP/FiniteModeMinimal.lean` |
| `41b2c4cb75ee89772631ed4fc8dd50b837de4dcb4195a260f64c8a085bbc9928` | `APEX/Lean/APEX/PXP/FiniteModeWindow.lean` |
| `16ca11cd3dabf15a48e2619a30a4c31680d635290bdf1f3ead56bf8454453817` | `APEX/Lean/APEX/PXP/HurwitzGroupAlgebra.lean` |
| `b0b95dcb6e03caa2918de0c0528b74aeb8d0871ff852c541e293c08d75024b70` | `APEX/Lean/APEX/PXP/HurwitzModes.lean` |
| `1ed7c1e7c896bb36d6d079adaa8c23992b2b73675abef89fde29c12d028b5721` | `APEX/Lean/APEX/PXP/HurwitzNaturality.lean` |
