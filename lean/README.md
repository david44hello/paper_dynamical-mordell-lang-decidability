# Fixed-variable Diophantine roots and unipotent hyperplane hitting

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_dynamical-mordell-lang-decidability).

For each fixed k ≥ 1, two existence questions have total computable
many-one reductions to one another. Does an integer polynomial in k
variables vanish at a tuple of natural numbers? Can nonnegative powers of
k commuting unipotent integer matrices send an integer vector into the
kernel of a nonzero integer row? Both reductions preserve k. The matrix
dimension is positive and may vary.

The comparison covers the integer-matrix case of Remark 4.11. It gives no
running-time bound or standalone decidability or undecidability conclusion.

See the [proof guide](WHAT_TO_READ.md) for the hypotheses and the other
library results.

## How to verify

Install Lean through elan, Python 3, ripgrep and GNU Coreutils. From this
directory run

```sh
bash scripts/check.sh
```

The command checks the frozen hashes, builds the library and audits the
mapped declarations. The expected final line is

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
