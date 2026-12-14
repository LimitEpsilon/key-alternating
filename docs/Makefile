TEX = latexmk -pdf -pdflatex=pdflatex -f -interaction=nonstopmode
all : main.pdf

main.pdf : *.tex
	$(TEX) main.tex

clean :
	latexmk -C

.PHONY : all clean
