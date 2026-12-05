LATEX = pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

main.pdf: main.tex
	$(LATEX) $(FLAGS) main.tex
	$(LATEX) $(FLAGS) main.tex
	$(LATEX) $(FLAGS) main.tex

clean:
	rm -f main.aux main.log main.out

.PHONY: clean
