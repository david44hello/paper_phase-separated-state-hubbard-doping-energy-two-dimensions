# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HubbardCoexistence.iterated_limits_exist` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.joint_limits_exist` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.section_1_1_exchange_density` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardDoping.eInfty_genuine` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardDoping.scalingSequence_exists` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardDoping.section_1_3_minimal_energy` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardDoping.section_1_3_undoped_energy` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.prop_5_6` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_1_2_energy` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_1_2_energy_iterated` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_1_2_states` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_1_2_states_iterated` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_1_3` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_2_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_5_3_continuum` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardPlane.theorem_5_3_lattice` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
