# ACMGI-000 · How Much Light Does a Square Need?

**M. H. Alberto** · An illustrated introduction

[PDF](paper.pdf) · [LaTeX and TikZ](latex/paper.tex) · [Worked checks](verification.md) · [Motivation](motivation.md)

The fifteen sections begin with a pencil, a square and a question about six lamps. The paper contains twenty figures and worked problems with solutions.

| Sections | What to explore |
| --- | --- |
| 1–3 | Draw the room and construct a fan with a ruler and compass. |
| 4–6 | Compare costs, detect dark points and solve the three-source problem. |
| 7–9 | Follow the powder analogy into the calibrated disk proof. The integral calculation is optional. |
| 10–12 | Compare two outlets, estimate the effect of moving a light and distinguish a limit from a minimum. |
| 13–15 | [Run the grid experiment](experiments/grid.py), try the closing problems and read the motivation. |

Run `python experiments/grid.py` from this directory. No external Python packages are required.

For the full mathematical argument see [ACMGI-001](../01-square-illumination/). To rebuild, run `pdflatex paper.tex` twice in `latex/` and copy the resulting PDF to this directory.
